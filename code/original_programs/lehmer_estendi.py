#!/usr/bin/env sage-python
"""
Estensione "a finestra" di un codice di Lehmer (Def. 2.4 di arXiv:2509.20981), un livello alla
volta: un modo veloce per CERCARE un codice su tutto il gruppo. Non dimostra la non esistenza:
per quella serve lehmer_profondo.py.

Si parte da un codice su W(<=K) salvato da lehmer_profondo.py o da lehmer_E6_parallelo.py
(--codice), oppure da un cubo SAT del file di stato di lehmer_profondo.py (--stato): in quel caso
si risolve prima il cubo su W(<=K), per avere un codice completo.

Per passare da W(<=K) a W(<=K+1) si tengono fissi i codici dei livelli bassi e kissat e' libero
solo in cima. Con finestra f restano fissi i codici di W(<=K+1-f):
  finestra 1: tutto W(<=K) e' fisso, kissat sceglie solo i codici di lunghezza K+1;
  finestra 2: e' fisso W(<=K-1), kissat puo' cambiare anche i codici di lunghezza K;
  e cosi' via.
Con quasi tutto fissato kissat risponde in fretta. Se una finestra e' UNSAT (quel codice non si
estende cosi') si prova la successiva, fino a --finestra-max. La CNF di W(<=K+1) si scrive una
volta per livello: tra una finestra e l'altra cambiano solo i letterali fissati.

Ogni codice trovato viene verificato sulla definizione completa, come in lehmer_profondo.py, e
salvato in codice_<tipo>_l<K><suffisso>.json. Se si arriva al livello di w0, il gruppo HA codici
di Lehmer. Con --riprendi si riparte dall'ultimo codice salvato con lo stesso suffisso.

Uso:
  sage-python lehmer_estendi.py --tipo E6 --codice codice_E6_l12.json --kissat /percorso/kissat
  sage-python lehmer_estendi.py --tipo E6 --stato stato_E6_parte1di2.jsonl --livello 21
"""

import argparse
import glob
import json
import os
import re
import shutil
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lehmer_E6_parallelo as L                                   # noqa: E402
import lehmer_archi as A                                          # noqa: E402
import lehmer_profondo as P                                       # noqa: E402


def prepara(S, K, a):
    """Scrive in DIMACS la CNF di W(<=K) e prepara i dati per P._kissat; restituisce giu."""
    cnf, giu, nx = S.cnf(K)
    cartella = tempfile.mkdtemp(prefix=f"estendi_{a.tipo}_l{K}_", dir=a.cartella_cnf)
    parti, _byte = L.scrivi_dimacs(cnf, cartella, a.processi)
    P.D.clear()
    P.D.update(nvars=cnf.nvars, nclausole=len(cnf), parti=parti, cartella=cartella, nx=nx,
               kissat=a.kissat, opzioni=a.opzioni_kissat.split(), portfolio=max(1, a.portfolio))
    print(f"\n W(<={K}): {L.num(S.offset[K + 1])} elementi, CNF {L.num(cnf.nvars)} variabili, "
          f"{L.num(len(cnf))} clausole, {L.num(len(cnf.lits))} letterali", flush=True)
    return giu


def tenta(S, giu, fisso, a):
    """kissat sulla CNF preparata, con i codici di `fisso` (un cubo) fissati."""
    lits = P.letterali(S, fisso, giu)
    if lits is None:
        return ("UNSAT", None, 0.0, 0.0, "")
    return P._kissat(lits, False, a.tempo_max)


def riga(etichetta, esito, t, mem, conf):
    vince = f", vince kissat {conf}" if conf else ""
    print(f"    {etichetta}: {esito:<7} in {t:8.1f} s   (memoria kissat {mem:4.1f} GB{vince})",
          flush=True)


def codice_da(S, K, giu, vere, a):
    """Decodifica una soluzione su W(<=K), la verifica e la salva. Restituisce il codice come
    cubo (i monomi nell'ordine per livelli) e il nome del file."""
    phi = A.decodifica(S.liv[:K + 1], giu, set(vere), S.r)
    assert len(phi) == S.offset[K + 1], "elemento senza codice"
    confrontabili, _c = L.verifica(S.liv[:K + 1], S.low[:K + 1], S.offset, phi, S.r, a.processi)
    nome = P.salva_codice(S.liv, phi, f"codice_{a.tipo}_l{K}{a.suffisso}.json")
    print(f"  codice su W(<={K}) corretto su {L.num(confrontabili)} coppie confrontabili, "
          f"salvato in {nome}", flush=True)
    return [list(phi[S.posizioni[n]]) for n in range(S.offset[K + 1])], nome


def partenza(S, a):
    """Il cubo da cui partire, il suo livello e il file da cui viene."""
    if a.riprendi:
        salvati = []
        for f in glob.glob(f"codice_{a.tipo}_l*{a.suffisso}.json"):
            m = re.fullmatch(rf"codice_{a.tipo}_l(\d+){re.escape(a.suffisso)}\.json", f)
            if m:
                salvati.append((int(m.group(1)), f))
        if salvati:
            _K, f = max(salvati)
            cubo, K = P.carica_codice(S, f)
            print(f"  ripresa: codice su W(<={K}) da {f}", flush=True)
            return cubo, K, f
    if a.codice:
        cubo, K = P.carica_codice(S, a.codice)
        print(f"  partenza: codice su W(<={K}) da {a.codice}", flush=True)
        return cubo, K, a.codice
    if a.stato:
        eventi = []
        with open(a.stato) as f:                 # lehmer_profondo.py puo' starci scrivendo
            for r in f:
                try:
                    eventi.append(json.loads(r))
                except ValueError:
                    pass                         # ultima riga a meta'
        eventi = [e for e in eventi if "esito" in e]
        sat = [e for e in eventi if e.get("esito") == "SAT"]
        if not sat:
            raise SystemExit(f"{a.stato}: nessun cubo SAT")
        K = a.livello if a.livello is not None else max(e["K"] for e in sat)
        cubi = [e["cubo"] for e in sat if e["K"] == K]
        if len(cubi) < a.indice:
            raise SystemExit(f"{a.stato}: a W(<={K}) ci sono {len(cubi)} cubi SAT")
        print(f"  partenza: cubo SAT {a.indice} di {len(cubi)} a W(<={K}), da {a.stato}",
              flush=True)
        return cubi[a.indice - 1], K, a.stato
    raise SystemExit("serve --codice oppure --stato (o --riprendi, se ci sono codici salvati)")


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tipo", default="E6")
    p.add_argument("--codice", default=None,
                   help="codice di partenza (JSON: parola ridotta -> monomio)")
    p.add_argument("--stato", default=None,
                   help="file di stato di lehmer_profondo.py: si parte da un suo cubo SAT")
    p.add_argument("--livello", type=int, default=None,
                   help="con --stato: livello del cubo SAT (default: l'ultimo con un SAT)")
    p.add_argument("--indice", type=int, default=1,
                   help="con --stato: quale cubo SAT di quel livello (1 = il primo)")
    p.add_argument("--riprendi", action="store_true",
                   help="riparte dall'ultimo codice salvato con lo stesso --suffisso")
    p.add_argument("--fino", type=int, default=None,
                   help="ultimo livello (default: quello di w0, cioe' tutto il gruppo)")
    p.add_argument("--finestra", type=int, default=1, help="prima finestra da provare")
    p.add_argument("--finestra-max", type=int, default=6, help="finestra piu' larga da provare")
    p.add_argument("--tempo-max", type=int, default=0,
                   help="secondi per tentativo (0 = nessun limite)")
    p.add_argument("--portfolio", type=int, default=2,
                   help="kissat per tentativo, con configurazioni diverse (normale, --sat, ...)")
    p.add_argument("--processi", type=int, default=os.cpu_count(),
                   help="processi per costruire la CNF e per la verifica")
    p.add_argument("--kissat", default=None)
    p.add_argument("--opzioni-kissat", default="")
    p.add_argument("--cartella-cnf", default=".", help="dove scrivere i DIMACS (disco locale)")
    p.add_argument("--suffisso", default="_estensione",
                   help="i codici vanno in codice_<tipo>_l<K><suffisso>.json")
    a = p.parse_args()
    a.kissat = L.trova_kissat(a.kissat)
    os.makedirs(a.cartella_cnf, exist_ok=True)
    t0 = time.perf_counter()
    W = L.gruppo(a.tipo)
    S = P.Struttura(W, a.fino or 10**6, a.processi)
    Kmax = len(S.liv) - 1
    intero = S.offset[-1] == W.cardinality()

    print("=" * 78)
    print(f" Estensione a finestra di un codice di Lehmer su {a.tipo}, fino a W(<={Kmax})"
          + (", cioe' tutto il gruppo" if intero else ""))
    print(f" finestre da {a.finestra} a {a.finestra_max}, {a.portfolio} kissat per tentativo, "
          f"--time={a.tempo_max}")
    print("=" * 78, flush=True)
    cubo, K, ultimo = partenza(S, a)
    if K > Kmax:
        raise SystemExit(f"il codice di partenza arriva a W(<={K}), oltre --fino {Kmax}")

    if len(cubo) < S.offset[K + 1]:              # un cubo: prima un codice completo su W(<=K)
        crono = L.Cronometro()
        giu = prepara(S, K, a)
        try:
            esito, dati, t, mem, conf = tenta(S, giu, cubo, a)
        finally:
            shutil.rmtree(P.D["cartella"], ignore_errors=True)
        riga(f"W(<={K}) cubo di partenza", esito, t, mem, conf)
        if esito != "SAT":
            raise SystemExit(f" il cubo di partenza e' {esito}: niente da estendere")
        cubo, ultimo = codice_da(S, K, giu, dati, a)
        crono.fase(f"W(<={K}): codice di partenza")

    ignoti, nessun_codice = False, False
    while K < Kmax:
        K1 = K + 1
        crono = L.Cronometro()
        giu = prepara(S, K1, a)
        trovato = None
        try:
            for f in range(a.finestra, a.finestra_max + 1):
                fisso_fino = K1 - f                  # restano fissi i codici di W(<=K1-f)
                if fisso_fino < 0:
                    break
                esito, dati, t, mem, conf = tenta(S, giu, cubo[:S.offset[fisso_fino + 1]], a)
                riga(f"W(<={K1}) finestra {f} (fisso W(<={fisso_fino}))", esito, t, mem, conf)
                if esito == "ERRORE":
                    raise RuntimeError(dati)
                if esito == "IGNOTO":                # una finestra piu' larga sarebbe piu' lenta
                    ignoti = True
                    break
                # fisso W(<=0) = nessun vincolo (L(e) = 0 comunque): UNSAT qui vale per ogni codice
                nessun_codice = esito == "UNSAT" and fisso_fino == 0
                if esito == "SAT":
                    trovato = dati
                    break
        finally:
            shutil.rmtree(P.D["cartella"], ignore_errors=True)
        if trovato is None:
            break
        cubo, ultimo = codice_da(S, K1, giu, trovato, a)
        K = K1
        crono.fase(f"W(<={K}): esteso")

    print("\n" + "=" * 78)
    print(" RISPOSTA")
    print("=" * 78)
    if K == Kmax and intero:
        print(f" ESISTE un codice di Lehmer di {a.tipo} (Definizione 2.4): W(<={K}) e' tutto il "
              "gruppo.")
        print(f" Il codice, verificato su tutte le coppie confrontabili, e' in {ultimo}.")
    elif K == Kmax:
        print(f" Esteso fino a W(<={K}), l'ultimo livello chiesto. Codice in {ultimo}.")
    elif nessun_codice:
        print(f" Fermo a W(<={K}): con la finestra piu' larga non era fissato nulla, e W(<={K + 1})")
        print(f" e' UNSAT. Quindi W(<={K + 1}) non ha codici e {a.tipo} NON ha codici di Lehmer.")
    elif ignoti:
        print(f" Fermo a W(<={K}): un tentativo verso W(<={K + 1}) ha superato --tempo-max.")
        print(f" Si puo' riprendere con --riprendi, un --tempo-max piu' alto e --finestra uguale")
        print(" all'ultima provata.")
    else:
        print(f" Fermo a W(<={K}): il codice in {ultimo} non si estende a W(<={K + 1}) con")
        print(f" finestre fino a {a.finestra_max}. Questo non esclude altri codici.")
    print(f"\n Tempo totale {(time.perf_counter() - t0) / 60:.1f} min.")


if __name__ == "__main__":
    main()
