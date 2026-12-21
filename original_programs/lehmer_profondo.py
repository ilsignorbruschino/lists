#!/usr/bin/env sage-python
"""
Ricerca a livelli progressivi: dimostrare che un gruppo (E6) non ha codici di Lehmer
(Def. 2.4 di arXiv:2509.20981), andando il piu' in profondita' possibile con il minimo di calcoli.

Tre riduzioni insieme:
  1. codifica sugli archi (lehmer_archi.py): la CNF di W(<=K) e' circa 20 volte piu' piccola di
     quella sui monomi, quindi entrano molti piu' kissat in parallelo;
  2. simmetrie: i codici possibili su W(<=2) (992 per E6) si dividono in classi per l'inversione
     w -> w^{-1} e per gli automorfismi del grafo di Coxeter (254 classi per E6). Se nessun codice
     estende il rappresentante di una classe, nessuno estende gli altri, perche' il simmetrico di
     un codice e' ancora un codice: basta un cubo per classe;
  3. filtraggio progressivo: un cubo UNSAT su W(<=K) resta UNSAT per ogni K' >= K, perche' ogni
     codice su W(<=K') si restringe a un codice su W(<=K). A ogni livello si risolvono solo i
     cubi ancora vivi; se a un livello non ne resta nessuno, il gruppo non ha codici.

Un cubo fissa i codici dei primi p elementi nell'ordine per livelli (e, s_1, ..., tutto W(<=2),
...). Se kissat non lo risolve entro --tempo-max secondi, il cubo viene diviso fissando i codici
degli elementi successivi (solo le scelte compatibili con W(<=livello)) e i pezzi tornano in coda,
con un limite di tempo doppio.
Con --sat-vivi i cubi gia' SAT al livello prima ripartono con l'opzione --sat di kissat
(utile se si cerca un codice; per dimostrare che non esiste e' meglio la modalita' normale).

Basta un cubo SAT per classe a ogni livello: quando una classe (divisa in pezzi) ne ha uno, i
suoi pezzi non ancora risolti passano al livello dopo senza chiamare kissat ("rinviati").

Con --passo 2 si prova un livello ogni due: un cubo UNSAT a un livello saltato e' UNSAT anche al
successivo, quindi la conclusione non cambia, e i cubi che restano vivi costano meno solver.

Lo stato (esito di ogni cubo a ogni livello) e' scritto riga per riga in --stato (JSON lines):
rilanciando lo stesso comando, la ricerca riprende da dove si era fermata.

A ogni livello con un cubo SAT il codice trovato viene verificato sulla definizione completa e
salvato in codice_<tipo>_l<K>[_parte<i>di<n>].json (parola ridotta -> monomio, lo stesso formato
di lehmer_E6_parallelo.py). Se l'ultimo livello e' quello di w0, W(<=K) e' tutto il gruppo: un
cubo SAT li' vuol dire che il gruppo HA codici di Lehmer, e la risposta finale lo dice.

Con --portfolio N ogni cubo va a N kissat con configurazioni diverse (normale, --sat, --unsat,
poi semi diversi): vale il primo che risponde, gli altri vengono fermati. Ogni cubo usa N core e
N volte la memoria, quindi i cubi risolti insieme sono N volte di meno.

Uso:
  sage lehmer_profondo.py --tipo F4 --kissat /percorso/kissat      # controllo: tutto UNSAT a K = 9
  sage lehmer_profondo.py --tipo E6 --da 3 --fino 16 --kissat /percorso/kissat
"""

import argparse
import contextlib
import itertools
import json
import multiprocessing
import os
import queue
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lehmer_E6_parallelo as L                                   # noqa: E402
import lehmer_archi as A                                          # noqa: E402

import pycosat                                                     # noqa: E402

# Dati del livello corrente, ereditati dai processi del pool con il fork.
D = {}


# ---------------------------------------------------------------------------
# Livelli, coperture e intervalli, calcolati un livello alla volta
# ---------------------------------------------------------------------------

class Struttura:
    def __init__(self, W, fino, nproc):
        self.W, self.r, self.nproc = W, W.rank(), nproc
        self.liv = L.livelli(W, fino)
        self.offset = list(itertools.accumulate([0] + [len(l) for l in self.liv]))
        self.posizioni = [(k, i) for k in range(len(self.liv)) for i in range(len(self.liv[k]))]
        self.cop, self.low = [[]], [[1]]
        self.piccole = {}

    def fino_a(self, K):
        """Calcola coperture e intervalli fino al livello K (solo quelli che mancano)."""
        L.G["liv"] = self.liv
        for k in range(len(self.cop), K + 1):
            compiti = [(k, a, b, max(1, 200 * (b - a) // len(self.liv[k])), 1000 * k + a)
                       for a, b in L.blocchi(len(self.liv[k]), 2 * self.nproc)]
            righe = [x for blocco in L.in_parallelo(L._coperture_blocco, compiti, self.nproc)
                     for x in blocco]
            self.cop.append(righe)
            self.low.append([(1 << (self.offset[k] + i)) | _or(self.low[k - 1], righe[i])
                             for i in range(len(self.liv[k]))])

    def cnf(self, K):
        self.fino_a(K)
        return A.cnf_archi(self.liv[:K + 1], self.cop[:K + 1], self.low[:K + 1], self.offset,
                           self.r)

    def piccola(self, K):
        """CNF di W(<=K) per i livelli bassi, tenuta in memoria per dividere i cubi."""
        if K not in self.piccole:
            cnf, giu, _nx = self.cnf(K)
            self.piccole[K] = ([list(c) for c in cnf.clausole()], cnf.nvars, giu)
        return self.piccole[K]


def _or(righe, indici):
    m = 0
    for j in indici:
        m |= righe[j]
    return m


def letterali(S, cubo, giu):
    """Letterali sugli archi che entrano nei primi len(cubo) elementi: l'arco v ⋖ w ha colore j
    se e solo se L(w) = L(v) + e_j. Gli elementi oltre la CNF (giu) vengono ignorati: il cubo
    diventa piu' largo, e un UNSAT resta valido. None se il cubo e' incoerente."""
    lits = []
    for n in range(1, min(len(cubo), S.offset[len(giu)])):
        k, i = S.posizioni[n]
        m = cubo[n]
        for v, d in giu[k][i]:
            mv = cubo[S.offset[k - 1] + v]
            diff = [a - b for a, b in zip(m, mv)]
            j = diff.index(1) if sorted(diff) == [0] * (S.r - 1) + [1] else None
            if j is not None and j not in d:
                return None
            lits.extend(x if c == j else -x for c, x in d.items())
    return lits


# ---------------------------------------------------------------------------
# Codici su file: {parola ridotta: monomio}, come in lehmer_E6_parallelo.py
# ---------------------------------------------------------------------------

def salva_codice(liv, phi, nome):
    """Salva un codice {(k, i): monomio}. Scrive prima un file temporaneo, cosi' chi legge non
    trova mai un file a meta'."""
    tmp = nome + ".tmp"
    with open(tmp, "w") as f:
        json.dump({" ".join(map(str, liv[k][i].reduced_word())) or "e": list(m)
                   for (k, i), m in sorted(phi.items())}, f, indent=0)
    os.replace(tmp, nome)
    return nome


def parole_livelli(S, K, cache):
    """Parole ridotte di W(<=K) nell'ordine per livelli, calcolate una volta per livello."""
    if K not in cache:
        cache.clear()
        cache[K] = [" ".join(map(str, S.liv[k][i].reduced_word())) or "e"
                    for k in range(K + 1) for i in range(len(S.liv[k]))]
    return cache[K]


def salva_classe(S, K, giu, vere, cl, a, cache):
    """Con --salva-classi: il codice su W(<=K) del primo cubo SAT di una classe, nello stesso
    formato di salva_codice, in codice_<tipo>_classe<n><suffisso>.json. Il file si riscrive a
    ogni livello, quindi contiene il livello piu' profondo raggiunto dalla classe. Serve come
    partenza per lehmer_finestra.py (che lo verifica con il criterio locale prima di usarlo)."""
    phi = A.decodifica(S.liv[:K + 1], giu, set(vere), S.r)
    assert len(phi) == S.offset[K + 1], "elemento senza codice"
    parole = parole_livelli(S, K, cache)
    nome = f"codice_{a.tipo}_classe{a.indice_classe[cl]:04d}{a.suffisso}.json"
    tmp = nome + ".tmp"
    with open(tmp, "w") as f:
        json.dump({parole[S.offset[k] + i]: list(m) for (k, i), m in sorted(phi.items())}, f,
                  indent=0)
    os.replace(tmp, nome)
    return nome


def carica_codice(S, nome):
    """Legge un codice salvato. Restituisce il cubo (i monomi nell'ordine per livelli) e il
    livello K; il codice deve coprire tutto W(<=K)."""
    with open(nome) as f:
        dati = json.load(f)
    pos = {S.liv[k][i]: (k, i) for k in range(len(S.liv)) for i in range(len(S.liv[k]))}
    phi = {}
    for parola, m in dati.items():
        w = (S.W.one() if parola == "e"
             else S.W.from_reduced_word([int(x) for x in parola.split()]))
        phi[pos[w]] = list(m)
    K = max(k for k, _i in phi)
    assert len(phi) == S.offset[K + 1], (f"{nome} non copre tutto W(<={K}): "
                                         f"{S.offset[K + 1] - len(phi)} elementi senza codice")
    return [phi[S.posizioni[n]] for n in range(S.offset[K + 1])], K


# ---------------------------------------------------------------------------
# Classi di simmetria dei codici su W(<=2)
# ---------------------------------------------------------------------------

def automorfismi_coxeter(W):
    """Automorfismi del grafo di Coxeter (con le etichette m_ij), come dizionari sui nodi."""
    from sage.all import Graph
    I = list(W.index_set())
    M = W.coxeter_matrix()
    archi = [(I[a], I[b], M[I[a], I[b]]) for a in range(len(I)) for b in range(a + 1, len(I))
             if M[I[a], I[b]] != 2]
    gr = Graph([I, archi], format="vertices_and_edges")
    return [{i: g(i) for i in I} for g in gr.automorphism_group(edge_labels=True)]


def codici_livello2(S):
    """Tutti i codici su W(<=2), come liste di monomi nell'ordine per livelli."""
    clausole, nvars, giu = S.piccola(2)
    archi = [x for k in (1, 2) for i in range(len(S.liv[k])) for _v, d in giu[k][i]
             for x in d.values()]
    n2 = S.offset[3]
    codici, blocchi = [], []
    while True:
        sol = pycosat.solve(clausole + blocchi, vars=nvars)
        if sol == "UNSAT":
            return codici
        vere = {v for v in sol if v > 0}
        phi = A.decodifica(S.liv[:3], giu, vere, S.r)
        codici.append([list(phi[S.posizioni[n]]) for n in range(n2)])
        blocchi.append([-x if x in vere else x for x in archi])


def classi(S, codici):
    W, r, I = S.W, S.r, list(S.W.index_set())
    pos = {S.liv[k][i]: S.offset[k] + i for k in range(3) for i in range(len(S.liv[k]))}
    parole = [S.liv[k][i].reduced_word() for (k, i) in S.posizioni[:S.offset[3]]]
    gruppo = [(g, inv) for g in automorfismi_coxeter(W) for inv in (False, True)]

    def azione(cod, g, inv):
        nuovo = [None] * len(cod)
        for n, parola in enumerate(parole):
            p = [g[s] for s in parola]
            w2 = W.from_reduced_word(p[::-1] if inv else p)
            m2 = [0] * r
            for t in range(r):
                m2[I.index(g[I[t]])] = cod[n][t]
            nuovo[pos[w2]] = m2
        return nuovo

    tutti = {json.dumps(c) for c in codici}
    rappresentanti, visti = [], set()
    for c in codici:
        chiave = json.dumps(c)
        if chiave in visti:
            continue
        orbita = {json.dumps(azione(c, g, inv)) for g, inv in gruppo}
        assert orbita <= tutti, "il simmetrico di un codice non e' un codice"
        visti |= orbita
        rappresentanti.append(json.loads(min(orbita)))
    return rappresentanti, len(gruppo)


# ---------------------------------------------------------------------------
# Divisione di un cubo
# ---------------------------------------------------------------------------

def codici_possibili(S, cubo):
    """I codici possibili per l'elemento successivo al cubo, compatibili con W(<=livello)."""
    n = len(cubo)
    k, i = S.posizioni[n]
    clausole, nvars, giu = S.piccola(k)
    lits = letterali(S, cubo, giu)
    if lits is None:
        return []
    archi = [x for _v, d in giu[k][i] for x in d.values()]
    unita = [[l] for l in lits]
    trovati, blocchi = [], []
    while True:
        sol = pycosat.solve(clausole + unita + blocchi, vars=nvars)
        if sol == "UNSAT":
            return trovati
        vere = {v for v in sol if v > 0}
        for v, d in giu[k][i]:
            js = [j for j, x in d.items() if x in vere]
            if js:
                m = list(cubo[S.offset[k - 1] + v])
                m[js[0]] += 1
                trovati.append(m)
                break
        blocchi.append([-x if x in vere else x for x in archi])


def dividi(S, cubo, quanti, K):
    """Pezzi del cubo: fissa i codici degli elementi successivi di W(<=K), uno alla volta,
    finche' i pezzi sono almeno `quanti`. I pezzi coprono tutte le estensioni del cubo."""
    pezzi = [cubo]
    while pezzi and len(pezzi) < quanti and len(pezzi[0]) < S.offset[K + 1]:
        pezzi = [c + [m] for c in pezzi for m in codici_possibili(S, c)]
    return pezzi


# ---------------------------------------------------------------------------
# kissat, in un processo del pool (o nel processo principale, da lehmer_estendi.py)
# ---------------------------------------------------------------------------

# Configurazioni per --portfolio N: si usano le prime N.
CONFIGURAZIONI = [[], ["--sat"], ["--unsat"]] + [[f"--seed={s}"] for s in range(1, 14)]


def _alimenta(proc, intestazione, parti):
    """Scrive sullo stdin di kissat l'intestazione con i letterali del cubo, poi la CNF."""
    try:
        proc.stdin.write(intestazione)
        for parte in parti:
            with open(parte, "rb") as f:
                shutil.copyfileobj(f, proc.stdin, 1 << 24)
    except (BrokenPipeError, ValueError, OSError):
        pass                                     # kissat fermato: ha gia' risposto un altro
    finally:
        try:
            proc.stdin.close()
        except (BrokenPipeError, ValueError, OSError):
            pass


def _kissat(lits, sat, tempo):
    """CNF del livello piu' i letterali del cubo. Con D["portfolio"] = N > 1 lancia N kissat
    (le prime N CONFIGURAZIONI) e tiene il primo che risponde SAT o UNSAT, fermando gli altri.
    Restituisce (esito, variabili vere se SAT, secondi, picco di memoria in GB, configurazione)."""
    intestazione = (f"p cnf {D['nvars']} {D['nclausole'] + len(lits)}\n"
                    + "".join(f"{l} 0\n" for l in lits)).encode()
    opzioni = ["-q", *D["opzioni"]]
    if tempo:
        opzioni.append(f"--time={tempo}")
    n = D.get("portfolio", 1)
    configurazioni = CONFIGURAZIONI[:n] if n > 1 else [["--sat"] if sat else []]
    t0 = time.perf_counter()
    with contextlib.ExitStack() as pila:
        corse = []
        for conf in configurazioni:
            fo = pila.enter_context(tempfile.TemporaryFile(dir=D["cartella"]))
            fe = pila.enter_context(tempfile.TemporaryFile(dir=D["cartella"]))
            proc = subprocess.Popen([D["kissat"], *opzioni, *conf], stdin=subprocess.PIPE,
                                    stdout=fo, stderr=fe, preexec_fn=L._muori_con_il_padre)
            scrittore = threading.Thread(target=_alimenta, args=(proc, intestazione, D["parti"]),
                                         daemon=True)
            scrittore.start()
            corse.append((conf, proc, fo, fe, scrittore))
        codici, vincitore, pausa = {}, None, 0.01
        while vincitore is None and len(codici) < len(corse):
            time.sleep(pausa)
            pausa = min(1.0, 1.5 * pausa)
            for j, (_c, proc, _fo, _fe, _s) in enumerate(corse):
                if j not in codici and proc.poll() is not None:
                    codici[j] = proc.returncode
                    if proc.returncode in (10, 20):
                        vincitore = j
                        break
        for _c, proc, _fo, _fe, _s in corse:     # ferma gli altri kissat del portfolio
            if proc.poll() is None:
                proc.kill()
        for _c, proc, _fo, _fe, scrittore in corse:
            proc.wait()
            scrittore.join()
        t = time.perf_counter() - t0
        mem = L.picco_gb(resource.RUSAGE_CHILDREN)
        if vincitore is None:
            if 0 in codici.values():             # almeno uno ha raggiunto --time
                return ("IGNOTO", None, t, mem, "")
            conf, _p, _fo, fe, _s = corse[0]
            fe.seek(0)
            return ("ERRORE", f"kissat {' '.join(conf)} e' uscito con codice {codici[0]}: "
                    + fe.read()[-2000:].decode(errors="replace"), t, mem, "")
        conf, _p, fo, _fe, _s = corse[vincitore]
        nome = " ".join(conf) or "normale"
        if codici[vincitore] == 20:
            return ("UNSAT", None, t, mem, nome)
        fo.seek(0)
        vere = [v for riga in fo.read().decode().splitlines() if riga.startswith("v ")
                for v in map(int, riga.split()[1:]) if 0 < v <= D["nx"]]
        return ("SAT", vere, t, mem, nome)


# ---------------------------------------------------------------------------
# Stato su file
# ---------------------------------------------------------------------------

class Stato:
    def __init__(self, percorso, intestazione):
        self.percorso = percorso
        self.eventi = []
        if os.path.exists(percorso):
            with open(percorso) as f:
                righe = [json.loads(r) for r in f if r.strip()]
            if righe and righe[0].get("intestazione") != intestazione:
                raise SystemExit(f"{percorso} e' di un'altra ricerca: {righe[0]} "
                                 f"(usa un altro --stato)")
            self.eventi = righe[1:]
        else:
            with open(percorso, "w") as f:
                f.write(json.dumps({"intestazione": intestazione}) + "\n")

    def scrivi(self, evento):
        with open(self.percorso, "a") as f:
            f.write(json.dumps(evento) + "\n")

    def riprendi(self, iniziali, K0, passo, Kmax):
        """Rigioca gli eventi: restituisce il livello da cui ripartire, i cubi ancora da
        risolvere a quel livello, quelli gia' passati al livello dopo, la storia (per --sat)
        e l'ultimo livello completato."""
        K, coda, prossimi, sat_prima = K0, {json.dumps(c): c for c in iniziali}, [], set()
        ultimo = None
        per_livello = {}
        for e in self.eventi:
            per_livello.setdefault(e["K"], []).append(e)
        while K in per_livello:
            for e in per_livello[K]:
                chiave = json.dumps(e["cubo"])
                coda.pop(chiave, None)
                if e["esito"] in ("SAT", "RINVIATO"):
                    prossimi.append(e["cubo"])
                elif e["esito"] == "DIVISO":
                    coda.update((json.dumps(p), p) for p in e["pezzi"])
            if coda:
                break
            sat_prima = {json.dumps(c) for c in prossimi}
            coda, prossimi = {json.dumps(c): c for c in prossimi}, []
            ultimo, K = K, successivo(K, passo, Kmax)
            if not coda:
                break
        return K, list(coda.values()), prossimi, sat_prima, ultimo


def successivo(K, passo, Kmax):
    return K + 1 if K >= Kmax else min(K + passo, Kmax)


# ---------------------------------------------------------------------------
# Un livello
# ---------------------------------------------------------------------------

def livello(S, K, coda, prossimi, sat_prima, stato, a, kissat):
    crono = L.Cronometro()
    cnf, giu, nx = S.cnf(K)
    # misurata su E6: un kissat usa 0,7-1,3 GB sia a l <= 8 (5,4 M letterali) sia a l <= 9 (10 M);
    # il doppio lascia spazio alle clausole imparate nei cubi lunghi
    stima = 2.0 * (0.6 + 16 * len(cnf.lits) / 2**30)
    libera = L.ram_totale_gb() - L.memoria_gb() - 3.0
    port = max(1, a.portfolio)                   # kissat per cubo
    if a.processi_sat:
        nsat = max(1, a.processi_sat // port)
    else:
        nsat = max(1, min(a.processi // port, int(libera // max(stima * port, 0.1))))
    quanti = f"{nsat} kissat" if port == 1 else f"{nsat} cubi alla volta, {port} kissat per cubo"
    print(f"\n W(<={K}): {L.num(sum(len(l) for l in S.liv[:K + 1]))} elementi, CNF "
          f"{L.num(cnf.nvars)} variabili, {L.num(len(cnf))} clausole, "
          f"{L.num(len(cnf.lits))} letterali; {len(coda)} cubi da risolvere, {quanti} "
          f"(stima {stima:.1f} GB l'uno)", flush=True)
    os.makedirs(a.cartella_cnf, exist_ok=True)
    cartella = tempfile.mkdtemp(prefix=f"archi_{a.tipo}_l{K}_", dir=a.cartella_cnf)
    try:
        parti, byte = L.scrivi_dimacs(cnf, cartella, a.processi)
        D.clear()
        D.update(nvars=cnf.nvars, nclausole=len(cnf), parti=parti, cartella=cartella, nx=nx,
                 kissat=kissat, opzioni=a.opzioni_kissat.split(), portfolio=port)
        del cnf
        risultati = queue.Queue()
        pool = multiprocessing.get_context("fork").Pool(nsat)
        conti = {"UNSAT": 0, "SAT": 0, "DIVISO": 0, "RINVIATO": 0}
        testimone, picco, in_corso, fatti = None, 0.0, 0, 0
        attesa = [(c, a.tempo_max) for c in coda]
        # Una classe (i codici su W(<=2), le prime voci del cubo) con un cubo SAT a questo
        # livello e' viva: i suoi altri cubi non ancora risolti passano al livello dopo senza
        # chiamare kissat. E' corretto, perche' un cubo UNSAT qui sarebbe UNSAT anche dopo.
        classe = lambda c: json.dumps(c[:S.offset[3]])            # noqa: E731
        classi_vive, in_volo, tempi = set(), {}, {}
        salvate, cache_parole = set(), {}                          # per --salva-classi

        def registra(cubo, esito, t, mem, conf=""):
            nonlocal fatti
            evento = {"K": K, "cubo": cubo, "esito": esito, "t": round(t, 1)}
            if conf:
                evento["kissat"] = conf
            stato.scrivi(evento)
            conti[esito] += 1
            fatti += 1
            if esito in ("SAT", "RINVIATO"):
                prossimi.append(cubo)
            vince = f", vince kissat {conf}" if conf else ""
            print(f"    W(<={K}) cubo {fatti:>4}: {esito:<8} in {t:8.1f} s   (in coda "
                  f"{len(attesa) + in_corso}, vivi finora {len(prossimi)}, "
                  f"memoria kissat {mem:4.1f} GB{vince})", flush=True)

        def prossimo():
            """Prima i cubi delle classi che non hanno ancora nessun cubo in esecuzione."""
            for n, (c, _t) in enumerate(attesa):
                if not in_volo.get(classe(c)):
                    return attesa.pop(n)
            return attesa.pop(0)

        def riempi():
            nonlocal in_corso
            while attesa and in_corso < nsat:
                cubo, tempo = prossimo()
                cl = classe(cubo)
                if cl in classi_vive:
                    registra(cubo, "RINVIATO", 0.0, 0.0)
                    continue
                in_corso += 1
                in_volo[cl] = in_volo.get(cl, 0) + 1
                tempi[json.dumps(cubo)] = tempo
                lits = letterali(S, cubo, giu)
                if lits is None:
                    risultati.put((cubo, ("UNSAT", None, 0.0, 0.0, "")))
                    continue
                sat = a.sat_vivi and json.dumps(cubo) in sat_prima
                pool.apply_async(_kissat, (lits, sat, tempo),
                                 callback=lambda r, c=cubo: risultati.put((c, r)),
                                 error_callback=lambda e, c=cubo: risultati.put(
                                     (c, ("ERRORE", repr(e), 0.0, 0.0, ""))))

        riempi()
        while in_corso:
            cubo, (esito, dati, t, mem, conf) = risultati.get()
            conf = conf if port > 1 else ""
            in_corso -= 1
            cl = classe(cubo)
            in_volo[cl] -= 1
            picco = max(picco, mem)
            if esito == "ERRORE":
                pool.terminate()
                raise RuntimeError(dati)
            if esito == "IGNOTO" and cl in classi_vive:
                registra(cubo, "RINVIATO", t, mem)
            elif esito == "IGNOTO":
                pezzi = dividi(S, cubo, a.pezzi, K)
                if pezzi == [cubo]:                      # W(<=K) gia' tutto fissato: senza limite
                    attesa.insert(0, (cubo, 0))
                elif not pezzi:                          # nessuna estensione gia' su W piu' piccolo
                    registra(cubo, "UNSAT", t, mem)
                else:
                    # ogni divisione raddoppia il tempo concesso ai pezzi: niente divisioni a catena
                    limite = 2 * tempi.get(json.dumps(cubo), a.tempo_max)
                    stato.scrivi({"K": K, "cubo": cubo, "esito": "DIVISO", "t": round(t, 1),
                                  "pezzi": pezzi})
                    conti["DIVISO"] += 1
                    print(f"    W(<={K}) cubo da {len(cubo)} elementi: oltre {t:.0f} s, "
                          f"diviso in {len(pezzi)} pezzi (limite {limite} s)", flush=True)
                    attesa.extend((pz, limite) for pz in pezzi)
            else:
                if esito == "SAT":
                    classi_vive.add(cl)
                    if testimone is None:
                        testimone = set(dati)
                    if getattr(a, "salva_classi", False) and cl not in salvate:
                        salvate.add(cl)
                        nome = salva_classe(S, K, giu, dati, cl, a, cache_parole)
                        print(f"    codice della classe {a.indice_classe[cl]} su W(<={K}) salvato in "
                              f"{nome}", flush=True)
                registra(cubo, esito, t, mem, conf)
            riempi()
        pool.close()
        pool.join()
        if getattr(a, "salva_classi", False):        # le classi morte qui non sono piu' partenze
            for cl in {classe(c) for c in coda} - classi_vive:
                nome = f"codice_{a.tipo}_classe{a.indice_classe[cl]:04d}{a.suffisso}.json"
                if os.path.exists(nome):
                    os.remove(nome)
    finally:
        shutil.rmtree(cartella, ignore_errors=True)
    if testimone is not None:                    # controllo della codifica su un codice trovato
        phi = A.decodifica(S.liv[:K + 1], giu, testimone, S.r)
        assert len(phi) == S.offset[K + 1], "elemento senza codice"
        confrontabili, _c = L.verifica(S.liv[:K + 1], S.low[:K + 1], S.offset, phi, S.r,
                                       a.processi)
        print(f"  un codice trovato a questo livello e' corretto su {L.num(confrontabili)} "
              f"coppie confrontabili", flush=True)
        nome = salva_codice(S.liv, phi, f"codice_{a.tipo}_l{K}{getattr(a, 'suffisso', '')}.json")
        print(f"  codice salvato in {nome}", flush=True)
    crono.fase(f"W(<={K}): {conti['UNSAT']} UNSAT, {conti['SAT']} SAT, "
               f"{conti['DIVISO']} divisi, {conti['RINVIATO']} rinviati")
    return prossimi


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tipo", default="E6")
    p.add_argument("--da", type=int, default=3, help="primo livello K (almeno 3)")
    p.add_argument("--fino", type=int, default=None, help="ultimo livello (default: w0)")
    p.add_argument("--processi", type=int, default=os.cpu_count())
    p.add_argument("--processi-sat", type=int, default=None,
                   help="kissat in parallelo (default: in base a RAM e core)")
    p.add_argument("--tempo-max", type=int, default=1800,
                   help="secondi per cubo prima di dividerlo (0 = nessun limite)")
    p.add_argument("--pezzi", type=int, default=16, help="pezzi minimi quando si divide un cubo")
    p.add_argument("--passo", type=int, default=1, help="distanza tra i livelli provati")
    p.add_argument("--kissat", default=None)
    p.add_argument("--opzioni-kissat", default="")
    p.add_argument("--sat-vivi", action="store_true",
                   help="kissat --sat per i cubi SAT al livello prima")
    p.add_argument("--portfolio", type=int, default=1,
                   help="kissat per cubo, con configurazioni diverse (normale, --sat, --unsat, "
                        "poi semi diversi): vale il primo che risponde")
    p.add_argument("--cartella-cnf", default=".", help="dove scrivere i DIMACS (disco locale)")
    p.add_argument("--stato", default=None, help="file dello stato (default: stato_<tipo>.jsonl)")
    p.add_argument("--parte", default=None,
                   help="i/n: solo una classe ogni n, a partire dalla i-esima, per dividere il "
                        "lavoro tra piu' macchine (ognuna con il suo file di stato)")
    p.add_argument("--salva-classi", action="store_true",
                   help="a ogni livello salva il codice di ogni classe viva in "
                        "codice_<tipo>_classe<n>.json (partenze per lehmer_finestra.py)")
    a = p.parse_args()
    assert a.da >= 3, "--da deve essere almeno 3: i cubi fissano gia' W(<=2)"
    kissat = L.trova_kissat(a.kissat)
    t0 = time.perf_counter()
    W = L.gruppo(a.tipo)
    S = Struttura(W, a.fino or 10**6, a.processi)
    Kmax = len(S.liv) - 1

    print("=" * 78)
    print(f" Codici di Lehmer su {a.tipo}: filtraggio progressivo con la codifica sugli archi")
    print(f" livelli da {a.da} a {Kmax}, kissat con --time={a.tempo_max}, {a.processi} processi"
          + (f", portfolio di {a.portfolio} kissat per cubo" if a.portfolio > 1 else ""))
    print("=" * 78, flush=True)
    codici = codici_livello2(S)
    rappresentanti, ordine = classi(S, codici)
    print(f"  codici su W(<=2): {len(codici)}; gruppo di simmetrie di ordine {ordine}: "
          f"{len(rappresentanti)} classi, un cubo per classe", flush=True)
    suffisso = ""
    if a.parte:
        i, n = map(int, a.parte.split("/"))
        assert 1 <= i <= n, "--parte i/n con 1 <= i <= n"
        rappresentanti = rappresentanti[i - 1::n]
        suffisso = f"_parte{i}di{n}"
        print(f"  parte {i} di {n}: {len(rappresentanti)} classi", flush=True)
    a.suffisso = suffisso                        # anche per i nomi dei file dei codici
    a.indice_classe = {json.dumps(r[:S.offset[3]]): n + 1 for n, r in enumerate(rappresentanti)}

    stato = Stato(a.stato or f"stato_{a.tipo}{suffisso}.jsonl",
                  {"tipo": a.tipo, "da": a.da, "classi": len(rappresentanti), "parte": a.parte,
                   "passo": a.passo})
    K, coda, prossimi, sat_prima, morti_a = stato.riprendi(rappresentanti, a.da, a.passo, Kmax)
    if stato.eventi:
        print(f"  ripresa dallo stato: livello {K}, {len(coda)} cubi da risolvere, "
              f"{len(prossimi)} gia' vivi al livello dopo", flush=True)

    while coda and K <= Kmax:
        prossimi = livello(S, K, coda, prossimi, sat_prima, stato, a, kissat)
        if not prossimi:
            coda, morti_a = [], K
            break
        sat_prima = {json.dumps(c) for c in prossimi}
        coda, prossimi, K = prossimi, [], successivo(K, a.passo, Kmax)

    print("\n" + "=" * 78)
    print(" RISPOSTA")
    print("=" * 78)
    if not coda and a.parte:
        print(f" Parte {a.parte}: tutti i cubi sono UNSAT entro W(<={morti_a}). Per concludere che")
        print(f" {a.tipo} non ha codici servono anche le altre parti.")
    elif not coda:
        print(f" Tutti i cubi sono UNSAT entro W(<={morti_a}): {a.tipo} NON ha codici di Lehmer")
        print(" (Definizione 2.4). Ogni classe di simmetria dei codici su W(<=2) muore a un")
        print(f" livello <= {morti_a}, e i cubi coprono tutti i codici possibili.")
    elif S.offset[-1] == W.cardinality():
        # W(<=Kmax) e' tutto il gruppo, e almeno un cubo e' SAT li': un codice su tutto W
        nome = f"codice_{a.tipo}_l{Kmax}{suffisso}.json"
        print(f" Arrivati a W(<={Kmax}), cioe' a tutto {a.tipo}, con {len(coda)} cubi vivi:")
        print(f" {a.tipo} HA codici di Lehmer (Definizione 2.4).")
        if os.path.exists(nome):
            print(f" Un codice, verificato su tutte le coppie confrontabili, e' in {nome}.")
        else:
            print(" Il codice non e' su file: l'ultimo livello era stato risolto da una versione")
            print(" precedente dello script.")
    else:
        print(f" Arrivati a W(<={Kmax}) con {len(coda)} cubi ancora vivi: nessuna conclusione.")
    print(f"\n Tempo totale {(time.perf_counter() - t0) / 60:.1f} min. Stato in {stato.percorso}.")


if __name__ == "__main__":
    main()
