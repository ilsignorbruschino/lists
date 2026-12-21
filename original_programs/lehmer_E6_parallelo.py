#!/usr/bin/env sage-python
"""
Codici di Lehmer (Definizione 2.4 di arXiv:2509.20981) su E6 ristretto a W(<=K),
con calcolo parallelo tramite il decoratore @parallel di Sage.

Domanda: esiste L: W(<=K) -> N^6 iniettiva, rank-preserving, con immagine un ideale
d'ordine e L^{-1} che preserva l'ordine di Bruhat?
  - se NO per qualche K, allora E6 non ammette alcun codice di Lehmer (risposta definitiva);
  - se SI, il codice parziale non dice nulla sul gruppo intero.

E' la stessa codifica SAT di verifica_sat_lehmer.py (vedi RIEPILOGO.md), con la stessa
normalizzazione L(s_i) = e_i e le stesse due potature dimostrate (supporto, scatola per
ranghi). Cambia solo il modo di calcolarla:

  fase 1  coperture di Bruhat (bruhat_lower_covers, controllate con bruhat_le)   @parallel
  fase 2  monomi ammissibili per ogni elemento                                    @parallel
  fase 3  clausole di monotonia (la parte piu' grossa della CNF)                 @parallel
  fase 4  clausole di funzione e iniettivita'                                     seriale
  fase 5  ricerca SAT "cube and conquer": lo spazio delle soluzioni viene diviso
          in sottoproblemi disgiunti (cubi) fissando il codice di alcuni elementi;
          ogni cubo e' risolto da un solver separato (picosat o kissat)          @parallel
          - basta un cubo SAT per avere un codice (gli altri processi vengono fermati);
          - serve che TUTTI i cubi siano UNSAT per concludere che il codice non esiste.
          I cubi coprono tutto lo spazio: ogni elemento riceve per forza uno dei suoi
          monomi ammissibili, e i cubi sono il prodotto di queste scelte.
  fase 6  verifica diretta del codice trovato, su tutte le coppie                @parallel

La CNF e' tenuta in un array compatto, condiviso con i processi figli (fork con copia
in scrittura). Ogni solver pero' ha bisogno della sua memoria: il numero di processi
della fase 5 e' quindi limitato dalla RAM, non solo dai core.

Solver (--solver):
  picosat  (default) in memoria, tramite pycosat;
  kissat   programma esterno, di solito piu' veloce e con meno memoria. La CNF viene
           scritta una volta in DIMACS (fase 5a, in --cartella-cnf) e ogni kissat la legge
           dallo standard input, preceduta dai letterali del suo cubo. L'eseguibile si
           indica con --kissat (default: kissat nel PATH, oppure ~/solver/kissat*/build/kissat).

Uso:
  sage lehmer_E6_parallelo.py                         # E6, lunghezza <= 10
  sage lehmer_E6_parallelo.py --lunghezza 9
  sage lehmer_E6_parallelo.py --tipo F4 --lunghezza 9 # controllo: deve dare "nessun codice"
  sage lehmer_E6_parallelo.py --processi 4 --processi-sat 2
  sage lehmer_E6_parallelo.py --lunghezza 12 --solver kissat --cartella-cnf /tmp/$USER
"""

from sage.all import CoxeterGroup, CartanType
from sage.parallel.decorate import parallel

import argparse
import array
import bisect
import glob
import itertools
import json
import math
import os
import random
import resource
import shutil
import subprocess
import sys
import tempfile
import time


# Stato condiviso con i processi figli: viene riempito dal processo principale prima
# di ogni fase parallela e i figli lo ereditano con il fork, senza copiarlo.
G = {}


# ---------------------------------------------------------------------------
# Utilita'
# ---------------------------------------------------------------------------

def ram_totale_gb():
    """RAM installata (macOS e Linux)."""
    try:
        if sys.platform == "darwin":
            return int(subprocess.run(["sysctl", "-n", "hw.memsize"], capture_output=True,
                                      text=True).stdout) / 2**30
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30
    except Exception:
        return 16.0


def picco_gb(chi=resource.RUSAGE_SELF):
    """Picco di memoria del processo corrente, o dei suoi figli terminati con
    chi=RUSAGE_CHILDREN (ru_maxrss: byte su macOS, kB su Linux)."""
    rss = resource.getrusage(chi).ru_maxrss
    return rss / 2**30 if sys.platform == "darwin" else rss / 2**20


def memoria_gb():
    """Picco di memoria del processo principale."""
    return picco_gb()


def num(n):
    """Numero con il punto come separatore delle migliaia."""
    return f"{n:,}".replace(",", ".")


def blocchi(n, parti):
    """Divide range(n) in al piu' `parti` intervalli contigui [a, b)."""
    parti = max(1, min(parti, n))
    passo = math.ceil(n / parti)
    return [(a, min(a + passo, n)) for a in range(0, n, passo)]


def in_parallelo(funzione, compiti, ncpus):
    """Esegue funzione(*t) per ogni t con @parallel; restituisce i risultati in ordine."""
    f = parallel(p_iter="fork", ncpus=ncpus)(funzione)
    risultati = {}
    for (args, _kw), valore in f(compiti):
        if isinstance(valore, str) and valore.startswith("NO DATA"):
            raise RuntimeError(f"il processo per {funzione.__name__}{args} non ha restituito "
                               "dati (memoria esaurita?)")
        risultati[args] = valore
    return [risultati[tuple(t)] for t in compiti]


class Cronometro:
    def __init__(self):
        self.t0 = self.t = time.perf_counter()

    def fase(self, nome):
        ora = time.perf_counter()
        print(f"  {nome:<52} {ora - self.t:8.1f} s   (memoria {memoria_gb():4.1f} GB)",
              flush=True)
        self.t = ora

    def totale(self):
        return time.perf_counter() - self.t0


# ---------------------------------------------------------------------------
# Gruppo e livelli
# ---------------------------------------------------------------------------

def gruppo(tipo):
    ct = CartanType([tipo[0], int(tipo[1:])])
    try:
        return CoxeterGroup(ct, implementation="permutation")
    except Exception:
        return CoxeterGroup(ct, implementation="matrix")


def livelli(W, K):
    """Elementi di lunghezza <= K per lunghezza, generati in ampiezza.
    liv[1] e' nell'ordine di W.index_set()."""
    S = W.simple_reflections()
    I = list(W.index_set())
    liv = [[W.one()]]
    for _ in range(K):
        visti, nuovo = set(), []
        for w in liv[-1]:
            for i in I:
                if not w.has_right_descent(i):
                    u = w * S[i]
                    if u not in visti:
                        visti.add(u)
                        nuovo.append(u)
        if not nuovo:
            break
        liv.append(nuovo)
    return liv


def monomi(grado, r):
    """Tutti i vettori di N^r di grado dato."""
    return [tuple(b - a - 1 for a, b in zip((-1,) + c, c + (grado + r - 1,)))
            for c in itertools.combinations(range(grado + r - 1), r - 1)]


def ranghi_scatola(m):
    """Coefficienti di prod_j [m_j + 1]_q: numero di m' <= m per ogni grado."""
    coeff = [1]
    for a in m:
        nuovo = [0] * (len(coeff) + a)
        for t, c in enumerate(coeff):
            for s in range(a + 1):
                nuovo[t + s] += c
        coeff = nuovo
    return coeff


# ---------------------------------------------------------------------------
# Fase 1: coperture di Bruhat
# ---------------------------------------------------------------------------

def _coperture_blocco(k, a, b, campione, seme):
    liv = G["liv"]
    pos = {v: j for j, v in enumerate(liv[k - 1])}
    righe = [sorted(pos[v] for v in liv[k][i].bruhat_lower_covers()) for i in range(a, b)]
    n = b - a
    rnd = random.Random(seme)
    da_controllare = range(n) if campione is None else rnd.sample(range(n), min(campione, n))
    for t in da_controllare:
        w = liv[k][a + t]
        vero = [j for j, v in enumerate(liv[k - 1]) if v.bruhat_le(w)]
        if righe[t] != vero:
            raise AssertionError(f"coperture diverse da bruhat_le per {w.reduced_word()}")
    return righe


def coperture(liv, nproc, campione):
    compiti = []
    for k in range(1, len(liv)):
        for a, b in blocchi(len(liv[k]), 2 * nproc):
            c = None if campione is None else math.ceil(campione * (b - a) / len(liv[k]))
            compiti.append((k, a, b, c, 1000 * k + a))
    G["liv"] = liv
    risultati = in_parallelo(_coperture_blocco, compiti, nproc)
    cop = [[] for _ in liv]
    for (k, a, b, _c, _s), righe in zip(compiti, risultati):
        cop[k].extend(righe)
    return cop


def intervalli(liv, cop):
    """[e,w] come bitmask sugli indici globali: v <= w  <=>  bit di v acceso in low[k][i]."""
    offset = list(itertools.accumulate([0] + [len(l) for l in liv]))
    low = [[1]]
    for k in range(1, len(liv)):
        riga = []
        for i in range(len(liv[k])):
            mask = 1 << (offset[k] + i)
            for j in cop[k][i]:
                mask |= low[k - 1][j]
            riga.append(mask)
        low.append(riga)
    maschere = [((1 << len(liv[k])) - 1) << offset[k] for k in range(len(liv))]
    return low, maschere, offset


# ---------------------------------------------------------------------------
# Fase 2: monomi ammissibili (potature P1 e P2)
# ---------------------------------------------------------------------------

def _ammissibili_blocco(k, a, b):
    low, maschere, offset = G["low"], G["maschere"], G["offset"]
    mon, scatole, bit_s, r = G["mon"], G["scatole"], G["bit_s"], G["r"]
    out = []
    for i in range(a, b):
        L = low[k][i]
        ranghi_w = [(L & maschere[t]).bit_count() for t in range(k + 1)]
        ok = []
        for t, m in enumerate(mon[k]):
            if any(m[j] and not (L & bit_s[j]) for j in range(r)):
                continue                                   # P1: m_j > 0  =>  s_j <= w
            if any(x > y for x, y in zip(scatole[k][t], ranghi_w)):
                continue                                   # P2: scatola per ranghi
            ok.append(t)
        out.append(array.array("H", ok).tobytes())
    return out


def ammissibili(liv, nproc):
    compiti = [(k, a, b) for k in range(len(liv)) for a, b in blocchi(len(liv[k]), 2 * nproc)]
    risultati = in_parallelo(_ammissibili_blocco, compiti, nproc)
    amm = [[] for _ in liv]
    for (k, _a, _b), righe in zip(compiti, risultati):
        for byte in righe:
            amm[k].append(array.array("H", byte))
    return amm


# ---------------------------------------------------------------------------
# Fasi 3-4: CNF in forma compatta
# ---------------------------------------------------------------------------

class CNF:
    """Clausole in un unico array di letterali, piu' l'array delle posizioni finali."""

    def __init__(self, nvars):
        self.nvars = nvars
        self.lits = array.array("i")
        self.fine = array.array("q")

    def nuova(self):
        self.nvars += 1
        return self.nvars

    def aggiungi(self, c):
        self.lits.extend(c)
        self.fine.append(len(self.lits))

    def accoda(self, lits_byte, fine_byte):
        base = len(self.lits)
        self.lits.frombytes(lits_byte)
        self.fine.extend(base + f for f in array.array("q", fine_byte))

    def falso(self):
        v = self.nuova()
        self.aggiungi([v])
        self.aggiungi([-v])

    def al_piu_uno(self, lits):
        """Codifica sequenziale di Sinz: al piu' uno tra lits."""
        n = len(lits)
        if n <= 6:
            for a, b in itertools.combinations(lits, 2):
                self.aggiungi((-a, -b))
            return
        s = [self.nuova() for _ in range(n - 1)]
        self.aggiungi((-lits[0], s[0]))
        for i in range(1, n - 1):
            self.aggiungi((-lits[i], s[i]))
            self.aggiungi((-s[i - 1], s[i]))
            self.aggiungi((-lits[i], -s[i - 1]))
        self.aggiungi((-lits[n - 1], -s[n - 2]))

    def clausole(self):
        lits, a = self.lits, 0
        for b in self.fine:
            yield lits[a:b]
            a = b

    def __len__(self):
        return len(self.fine)


def variabile(k, i, t):
    """Variabile x[w,m] per w = liv[k][i], m = mon[k][t]; None se (w,m) non e' ammissibile."""
    arr = G["amm"][k][i]
    p = bisect.bisect_left(arr, t)
    if p < len(arr) and arr[p] == t:
        return G["base"][k][i] + p
    return None


def _monotonia_blocco(k, a, b):
    """Se x[w,m] e m_j > 0 allora x[v, m - e_j] per qualche copertura v di w."""
    amm, base, cop, giu, mon, r = G["amm"], G["base"], G["cop"], G["giu"], G["mon"], G["r"]
    lits, fine = array.array("i"), array.array("q")
    for i in range(a, b):
        for p, t in enumerate(amm[k][i]):
            xv = base[k][i] + p
            m = mon[k][t]
            for j in range(r):
                if m[j]:
                    c = giu[k][t][j]
                    lits.append(-xv)
                    for v in cop[k][i]:
                        y = variabile(k - 1, v, c)
                        if y is not None:
                            lits.append(y)
                    fine.append(len(lits))
    return lits.tobytes(), fine.tobytes()


def costruisci_cnf(liv, cop, amm, r, nproc, crono):
    mon = G["mon"]
    # numerazione delle variabili x[w,m]: consecutive, elemento per elemento
    base, prossima = [], 1
    for k in range(len(liv)):
        riga = []
        for i in range(len(liv[k])):
            riga.append(prossima)
            prossima += len(amm[k][i])
        base.append(riga)
    nx = prossima - 1
    G.update(amm=amm, base=base, cop=cop,
             giu=[[tuple(G["indice"][k - 1].get(m[:j] + (m[j] - 1,) + m[j + 1:], -1)
                         for j in range(r)) for m in mon[k]] if k else []
                  for k in range(len(liv))])
    cnf = CNF(nx)

    # fase 3 (parallela): monotonia
    compiti = [(k, a, b) for k in range(1, len(liv)) for a, b in blocchi(len(liv[k]), 4 * nproc)]
    for lb, fb in in_parallelo(_monotonia_blocco, compiti, nproc):
        cnf.accoda(lb, fb)
    crono.fase("fase 3  clausole di monotonia (@parallel)")

    # fase 4 (seriale): funzione e iniettivita'
    for k in range(len(liv)):
        per_monomio = {}
        for i in range(len(liv[k])):
            xs = list(range(base[k][i], base[k][i] + len(amm[k][i])))
            if not xs:
                cnf.falso()                          # nessun monomio possibile per w
                continue
            cnf.aggiungi(xs)                         # almeno un monomio
            cnf.al_piu_uno(xs)                       # al piu' un monomio
            for p, t in enumerate(amm[k][i]):
                per_monomio.setdefault(t, []).append(base[k][i] + p)
        for xs in per_monomio.values():
            cnf.al_piu_uno(xs)                       # iniettivita'
    if len(liv) > 1:                                 # normalizzazione L(s_i) = e_i
        for i in range(r):
            y = variabile(1, i, G["indice"][1][tuple(int(t == i) for t in range(r))])
            if y is None:
                cnf.falso()
            else:
                cnf.aggiungi([y])
    crono.fase("fase 4  clausole di funzione e iniettivita'")
    return cnf, nx


# ---------------------------------------------------------------------------
# Fase 5: cube and conquer
# ---------------------------------------------------------------------------

def genera_cubi(liv, amm, quanti):
    """Cubi disgiunti che coprono tutto lo spazio: prodotto delle scelte possibili per
    alcuni elementi corti. Scarta solo i cubi che usano due volte lo stesso monomio
    (vietato dall'iniettivita')."""
    cubi = [()]
    scelti = []
    for k in range(2, len(liv)):
        for i in range(len(liv[k])):
            if len(cubi) >= quanti:
                break
            if len(amm[k][i]) < 2:
                continue
            nuovi = []
            for cubo in cubi:
                usati = {t for (kk, _ii, t) in cubo if kk == k}
                for t in amm[k][i]:
                    if t not in usati:
                        nuovi.append(cubo + ((k, i, t),))
            cubi = nuovi
            scelti.append((k, i))
        if len(cubi) >= quanti:
            break
    letterali = [[variabile(k, i, t) for (k, i, t) in cubo] for cubo in cubi]
    return letterali, scelti


def _picosat_cubo(indice):
    import pycosat
    cnf, cubo, nx = G["cnf"], G["cubi"][indice], G["nx"]
    t0 = time.perf_counter()
    sol = pycosat.solve(itertools.chain(cnf.clausole(), ([l] for l in cubo)), vars=cnf.nvars)
    t = time.perf_counter() - t0
    mem = picco_gb()
    if isinstance(sol, str):
        return (sol, None, t, mem)          # "UNSAT" (o "UNKNOWN")
    vere = array.array("i", [v for v in sol if 0 < v <= nx])
    return ("SAT", vere.tobytes(), t, mem)


# --- kissat: CNF scritta una volta in DIMACS, letta da ogni kissat dallo stdin ---

def trova_kissat(indicato):
    candidati = [indicato] if indicato else (
        [shutil.which("kissat")] + sorted(glob.glob(os.path.expanduser("~/solver/kissat*/build/kissat"))))
    for c in candidati:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return os.path.abspath(c)
    raise SystemExit("kissat non trovato: indicalo con --kissat /percorso/di/kissat")


def _dimacs_blocco(c0, c1, percorso):
    """Scrive le clausole c0..c1-1 in DIMACS, una per riga, senza intestazione."""
    import numpy as np
    cnf = G["cnf"]
    fine = np.frombuffer(cnf.fine, dtype=np.int64)
    a = int(fine[c0 - 1]) if c0 else 0
    lits = np.frombuffer(cnf.lits, dtype=np.int32)[a:int(fine[c1 - 1])]
    con_zeri = np.insert(lits, fine[c0:c1] - a, 0)
    # " 0 " compare solo come fine di clausola: nessun letterale e' 0 e nessuna clausola e' vuota
    testo = " ".join(map(str, con_zeri.tolist())).replace(" 0 ", " 0\n") + "\n"
    with open(percorso, "w") as f:
        f.write(testo)
    return os.path.getsize(percorso)


def scrivi_dimacs(cnf, cartella, nproc):
    """CNF in DIMACS, divisa in parti numerate (lette poi in ordine); restituisce
    l'elenco delle parti e la dimensione totale in byte."""
    G["cnf"] = cnf
    compiti = [(c0, c1, os.path.join(cartella, f"parte_{n:04d}.cnf"))
               for n, (c0, c1) in enumerate(blocchi(len(cnf), 8 * nproc))]
    byte = sum(in_parallelo(_dimacs_blocco, compiti, nproc))
    G.pop("cnf")
    return [p for _c0, _c1, p in compiti], byte


def _muori_con_il_padre():
    """Eseguita nel figlio prima di kissat. Su Linux kissat riceve SIGKILL se muore il
    processo che lo ha lanciato: @parallel chiude i suoi processi con SIGKILL, e senza
    questo kissat resterebbe in esecuzione (anche dopo un pkill -f lehmer_E6_parallelo)."""
    if sys.platform.startswith("linux"):
        import ctypes
        ctypes.CDLL(None).prctl(1, 9)       # PR_SET_PDEATHSIG = 1, SIGKILL = 9


def _kissat_cubo(indice):
    cubo, nx, cartella = G["cubi"][indice], G["nx"], G["cartella"]
    radice = os.path.join(cartella, f"cubo_{indice:05d}")
    intestazione = (f"p cnf {G['nvars']} {G['nclausole'] + len(cubo)}\n"
                    + "".join(f"{l} 0\n" for l in cubo)).encode()
    t0 = time.perf_counter()
    with open(radice + ".out", "wb") as fo, open(radice + ".err", "wb") as fe:
        proc = subprocess.Popen([G["kissat"], "-q", *G["opzioni_kissat"]], stdin=subprocess.PIPE,
                                stdout=fo, stderr=fe, preexec_fn=_muori_con_il_padre)
        with open(radice + ".pid", "w") as f:
            f.write(str(proc.pid))
        try:
            proc.stdin.write(intestazione)
            for parte in G["parti"]:
                with open(parte, "rb") as f:
                    shutil.copyfileobj(f, proc.stdin, 1 << 24)
            proc.stdin.close()
        except BrokenPipeError:             # kissat e' uscito prima: lo dice il codice d'uscita
            pass
        codice = proc.wait()
    t = time.perf_counter() - t0
    mem = picco_gb(resource.RUSAGE_CHILDREN)
    try:
        if codice == 20:
            return ("UNSAT", None, t, mem)
        if codice != 10:
            with open(radice + ".err", errors="replace") as f:
                errore = f.read()[-2000:]
            return ("ERRORE", f"kissat (cubo {indice + 1}) e' uscito con codice {codice}: {errore}",
                    t, mem)
        vere = array.array("i")
        with open(radice + ".out") as f:
            for riga in f:
                if riga.startswith("v "):
                    vere.extend(v for v in map(int, riga.split()[1:]) if 0 < v <= nx)
        return ("SAT", vere.tobytes(), t, mem)
    finally:
        for estensione in (".out", ".err", ".pid"):
            try:
                os.remove(radice + estensione)
            except OSError:
                pass


def chiudi_kissat_rimasti(cartella):
    """Dopo un cubo SAT @parallel uccide i suoi processi: su macOS i loro kissat restano
    orfani. Li ritrova dai file .pid e li chiude (su Linux ci pensa gia' PDEATHSIG)."""
    for nome in glob.glob(os.path.join(cartella, "cubo_*.pid")):
        try:
            with open(nome) as f:
                pid = int(f.read())
            comando = subprocess.run(["ps", "-p", str(pid), "-o", "comm="],
                                     capture_output=True, text=True).stdout
            if "kissat" in comando:
                os.kill(pid, 9)
        except (OSError, ValueError):
            pass


def ricerca_sat(cubi, ncpus, risolutore, nome_solver):
    """Risolve i cubi in parallelo; si ferma al primo SAT. Le altre informazioni
    (CNF o file DIMACS) sono gia' in G."""
    G["cubi"] = cubi
    f = parallel(p_iter="fork", ncpus=ncpus)(risolutore)
    esiti, vere, picco = [], None, 0.0
    for (args, _kw), valore in f(list(range(len(cubi)))):
        if isinstance(valore, str) and valore.startswith("NO DATA"):
            raise RuntimeError(f"il {nome_solver} del cubo {args[0] + 1} non ha restituito dati "
                               "(memoria esaurita?): riprova con meno --processi-sat")
        esito, dati, t, mem = valore
        if esito == "ERRORE":
            raise RuntimeError(dati)
        picco = max(picco, mem)
        esiti.append(esito)
        print(f"    cubo {args[0] + 1:>3}/{len(cubi)}: {esito:<6} in {t:7.1f} s  "
              f"(memoria del {nome_solver} {mem:4.1f} GB)", flush=True)
        if esito == "UNKNOWN":
            raise RuntimeError(f"{nome_solver} ha restituito UNKNOWN")
        if esito == "SAT":
            vere = array.array("i", dati)
            break                                   # @parallel ferma gli altri processi
    return vere, esiti, picco


# ---------------------------------------------------------------------------
# Fase 6: verifica del codice trovato
# ---------------------------------------------------------------------------

def _verifica_blocco(a, b, campione, seme):
    """Per ogni coppia (u, w) con L(u) <= L(w): controlla u <= w. Le relazioni sono lette
    dagli intervalli [e,w]; un campione e' ricontrollato con bruhat_le."""
    E, phi, low, offset, liv = G["E"], G["phi"], G["low"], G["offset"], G["liv"]
    inizio_livello = G["inizio_livello"]
    confrontabili = 0
    rnd = random.Random(seme)
    campionate = []
    for ia in range(a, b):
        ka, i = E[ia]
        pa, bit = phi[ia], 1 << (offset[ka] + i)
        for ib in range(inizio_livello[ka], len(E)):
            pb = phi[ib]
            if all(x <= y for x, y in zip(pa, pb)):
                kb, j = E[ib]
                if not (low[kb][j] & bit):
                    raise AssertionError(f"l'inversa non e' monotona su {E[ia]}, {E[ib]}")
                confrontabili += 1
                if len(campionate) < campione:
                    campionate.append((ia, ib))
                elif rnd.random() < 0.01:
                    campionate[rnd.randrange(campione)] = (ia, ib)
    for ia, ib in campionate:
        u, w = liv[E[ia][0]][E[ia][1]], liv[E[ib][0]][E[ib][1]]
        if not u.bruhat_le(w):
            raise AssertionError("bruhat_le smentisce gli intervalli calcolati")
    return confrontabili, len(campionate)


def verifica(liv, low, offset, phi_dict, r, nproc):
    E = [(k, i) for k in range(len(liv)) for i in range(len(liv[k]))]
    phi = [phi_dict[e] for e in E]
    assert len(set(phi)) == len(E), "non iniettiva"
    assert all(sum(phi[n]) == E[n][0] for n in range(len(E))), "non rank-preserving"
    immagine = set(phi)
    for m in immagine:
        for j in range(r):
            if m[j] and m[:j] + (m[j] - 1,) + m[j + 1:] not in immagine:
                raise AssertionError("l'immagine non e' un ideale")
    G.update(E=E, phi=phi, low=low, offset=offset, liv=liv,
             inizio_livello=[offset[k] for k in range(len(liv))])
    compiti = [(a, b, 200, a) for a, b in blocchi(len(E), 4 * nproc)]
    risultati = in_parallelo(_verifica_blocco, compiti, nproc)
    return sum(c for c, _ in risultati), sum(s for _, s in risultati)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tipo", default="E6")
    p.add_argument("--lunghezza", type=int, default=10)
    p.add_argument("--processi", type=int, default=os.cpu_count(),
                   help="processi per le fasi 1, 2, 3, 6 (default: tutti i core)")
    p.add_argument("--processi-sat", type=int, default=None,
                   help="solver in parallelo nella fase 5 (default: in base alla RAM)")
    p.add_argument("--cubi", type=int, default=None,
                   help="numero minimo di cubi (default: 2 x processi-sat)")
    p.add_argument("--campione-bruhat", type=int, default=200,
                   help="elementi per livello controllati con bruhat_le (0 = tutti)")
    p.add_argument("--solver", choices=["picosat", "kissat"], default="picosat")
    p.add_argument("--kissat", default=None, help="eseguibile di kissat")
    p.add_argument("--opzioni-kissat", default="",
                   help="opzioni passate a kissat, per esempio \"--sat\"")
    p.add_argument("--cartella-cnf", default=".",
                   help="dove scrivere la CNF in DIMACS per kissat (meglio un disco locale)")
    p.add_argument("--conserva-cnf", action="store_true",
                   help="non cancellare i file DIMACS alla fine")
    a = p.parse_args()
    campione = None if a.campione_bruhat == 0 else a.campione_bruhat
    nproc = a.processi
    if a.solver == "kissat":
        eseguibile = trova_kissat(a.kissat)
        versione = subprocess.run([eseguibile, "--version"], capture_output=True,
                                  text=True).stdout.strip()

    print("=" * 78)
    print(f" Codici di Lehmer (Def. 2.4) su {a.tipo} ristretto alle lunghezze <= {a.lunghezza}")
    print(f" {nproc} processi, RAM {ram_totale_gb():.0f} GB, solver "
          + (f"kissat {versione} {a.opzioni_kissat}".rstrip() if a.solver == "kissat"
             else "picosat"))
    print("=" * 78, flush=True)
    crono = Cronometro()

    W = gruppo(a.tipo)
    r = W.rank()
    liv = livelli(W, a.lunghezza)
    K = len(liv) - 1
    print(f"  elementi: {sum(map(len, liv))} su {W.cardinality()}, per lunghezza "
          f"{[len(l) for l in liv]}")
    crono.fase("livelli")

    cop = coperture(liv, nproc, campione)
    crono.fase("fase 1  coperture di Bruhat (@parallel)")

    low, maschere, offset = intervalli(liv, cop)
    mon = [monomi(k, r) for k in range(K + 1)]
    G.update(low=low, maschere=maschere, offset=offset, mon=mon, r=r,
             indice=[{m: t for t, m in enumerate(mon[k])} for k in range(K + 1)],
             scatole=[[ranghi_scatola(m) for m in mon[k]] for k in range(K + 1)],
             bit_s=[1 << (offset[1] + j) for j in range(r)])
    amm = ammissibili(liv, nproc)
    crono.fase("fase 2  monomi ammissibili (@parallel)")

    cnf, nx = costruisci_cnf(liv, cop, amm, r, nproc, crono)
    print(f"  CNF: {num(cnf.nvars)} variabili ({num(nx)} del tipo x[w,m]), "
          f"{num(len(cnf))} clausole, {num(len(cnf.lits))} letterali")

    # quanti solver in parallelo: ognuno ha bisogno della sua memoria
    riservata = 0.0
    if a.solver == "picosat":
        # tarata su E6 con l <= 9 (83 M letterali, 22 M clausole: 2,2 GB), piu' il 20%
        stima_gb = 1.2 * (len(cnf.lits) * 12 + len(cnf) * 60) / 2**30
        G.update(cnf=cnf, nx=nx)
        risolutore = _picosat_cubo
    else:
        # su E6 con l <= 9 kissat usa 2,2-2,9 GB: come picosat, ma con piu' margine
        stima_gb = 1.35 * (len(cnf.lits) * 12 + len(cnf) * 60) / 2**30
        os.makedirs(a.cartella_cnf, exist_ok=True)
        cartella = tempfile.mkdtemp(prefix=f"cnf_{a.tipo}_l{K}_", dir=a.cartella_cnf)
        cifre = len(str(cnf.nvars)) + 1.6                # cifre, segno e spazio per letterale
        serve = len(cnf.lits) * cifre + len(cnf) * 3
        libero = shutil.disk_usage(cartella).free
        if libero < 1.1 * serve:
            raise SystemExit(f"spazio insufficiente in {cartella}: servono circa "
                             f"{serve / 2**30:.0f} GB, liberi {libero / 2**30:.0f} GB")
        parti, byte = scrivi_dimacs(cnf, cartella, nproc)
        crono.fase("fase 5a CNF in DIMACS per kissat (@parallel)")
        print(f"  DIMACS: {byte / 2**30:.1f} GB in {len(parti)} parti, in {cartella}")
        G.update(nx=nx, nvars=cnf.nvars, nclausole=len(cnf), parti=parti, cartella=cartella,
                 kissat=eseguibile, opzioni_kissat=a.opzioni_kissat.split())
        riservata = byte / 2**30                         # i file restano nella cache del disco
        cnf = None                                       # kissat legge i file: l'array non serve
        risolutore = _kissat_cubo
    if a.processi_sat:
        nsat = a.processi_sat
    else:
        libera = ram_totale_gb() - memoria_gb() - riservata - 3.0
        nsat = max(1, min(nproc, int(libera // max(stima_gb, 0.1))))
    cubi, scelti = genera_cubi(liv, amm, a.cubi or 2 * nsat)
    print(f"  fase 5: {len(cubi)} cubi (fissando il codice di {len(scelti)} elementi), "
          f"{nsat} {a.solver} in parallelo, stima {stima_gb:.1f} GB per {a.solver}", flush=True)
    try:
        vere, esiti, picco = ricerca_sat(cubi, nsat, risolutore, a.solver)
    finally:
        if a.solver == "kissat":
            chiudi_kissat_rimasti(cartella)
            if not a.conserva_cnf:
                shutil.rmtree(cartella, ignore_errors=True)
    crono.fase("fase 5  ricerca SAT, cube and conquer (@parallel)")

    phi = None
    if vere is not None:
        cnf = None
        G.pop("cnf", None)
        piatte = [(base_i, k, i) for k in range(K + 1) for i, base_i in enumerate(G["base"][k])]
        chiavi = [b for b, _k, _i in piatte]
        phi = {}
        for v in vere:
            n = bisect.bisect_right(chiavi, v) - 1
            b0, k, i = piatte[n]
            assert (k, i) not in phi
            phi[(k, i)] = mon[k][amm[k][i][v - b0]]
        confrontabili, campionate = verifica(liv, low, offset, phi, r, nproc)
        crono.fase("fase 6  verifica del codice trovato (@parallel)")
        nome = f"codice_{a.tipo}_l{K}.json"
        with open(nome, "w") as f:
            json.dump({" ".join(map(str, liv[k][i].reduced_word())) or "e": list(m)
                       for (k, i), m in sorted(phi.items())}, f, indent=0)

    # ------------------------------------------------------------------ risposta
    print("\n" + "=" * 78)
    print(" RISPOSTA")
    print("=" * 78)
    if phi is None:
        assert len(esiti) == len(cubi) and all(e == "UNSAT" for e in esiti)
        print(f" Tutti i {len(cubi)} sottoproblemi sono UNSAT: NON esiste alcuna mappa")
        print(f" W(<={K}) -> N^{r} con le proprieta' della Definizione 2.4.")
        print(f" Poiche' la restrizione di un codice di Lehmer di {a.tipo} a W(<={K}) sarebbe una")
        print(f" tale mappa, {a.tipo} NON ammette alcun codice di Lehmer (Definizione 2.4).")
    else:
        print(f" ESISTE un codice di Lehmer su W(<={K}) di {a.tipo} ({len(phi)} elementi),")
        print(f" verificato su tutte le {num(confrontabili)} coppie confrontabili "
              f"({num(campionate)} ricontrollate con bruhat_le).")
        print(f" Codice salvato in {nome}.")
        print(f" Questo NON risponde alla domanda per {a.tipo} intero: un'eventuale ostruzione")
        print(f" si trova a lunghezza maggiore di {K}.")
    print(f"\n Tempo totale {crono.totale() / 60:.1f} min, memoria massima del processo "
          f"principale {memoria_gb():.1f} GB, di un {a.solver} {picco:.1f} GB.")


if __name__ == "__main__":
    main()
