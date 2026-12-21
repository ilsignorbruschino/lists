#!/usr/bin/env sage-python
"""
Codici di Lehmer (Def. 2.4 di arXiv:2509.20981) con una codifica SAT sugli ARCHI del
diagramma di Hasse di Bruhat, invece che sui monomi.

Riformulazione (con la normalizzazione L(s_i) = e_i). Un codice equivale a colorare alcune
coperture v ⋖ w con un colore j in {1..r}, che significa L(w) = L(v) + e_j, in modo che:
  (A) ogni arco ha al piu' un colore;
  (B) da ogni elemento sale al piu' un arco per colore;
  (C) in ogni elemento arriva dal basso al piu' un arco per colore;
  (D) ogni w != e ha almeno un arco colorato verso il basso;
  (E) quadrati: se v1 ⋖ w ha colore i e v2 ⋖ w ha colore j, con i != j, esiste u coperto
      da v1 e da v2 con u ⋖ v1 di colore j e u ⋖ v2 di colore i;
  (F) se v ⋖ w ha colore j, i colori sotto w sono quelli sotto v piu' j: C(w) = C(v) ∪ {j}.
Da un codice si ottiene la colorazione: per ogni j nel supporto di L(w) si colora j l'arco
L^{-1}(L(w) - e_j) ⋖ w. Viceversa, per induzione sulla lunghezza: (E) rende L(w) = L(v) + e_j
indipendente dall'arco scelto, (F) dice che i colori sotto w sono il supporto di L(w), quindi
l'immagine e' un ideale e L^{-1} e' monotona, e (B) da' l'iniettivita' (due elementi con lo
stesso codice m scendono, con un colore j del supporto, a elementi con codice m - e_j, che per
induzione coincidono e avrebbero due archi di colore j verso l'alto).

Vantaggio: la CNF cresce con il numero di coperture e di quadrati di W(<=K), non con il numero
di monomi, che a lunghezza k in rango 6 sono C(k+5,5). Ogni codice trovato viene ricontrollato
sulla definizione completa con la fase 6 di lehmer_E6_parallelo.py.

Uso:
  sage lehmer_archi.py --tipo F4 --lunghezza 9
  sage lehmer_archi.py --tipo E6 --lunghezza 10 --solver kissat --kissat /percorso/kissat
"""

import argparse
import itertools
import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lehmer_E6_parallelo as L                                   # noqa: E402


def cnf_archi(liv, cop, low, offset, r):
    bit_s = [1 << (offset[1] + j) for j in range(r)]
    cnf = L.CNF(0)
    # giu[k][i] = [(v, {colore: variabile})] per gli archi v ⋖ liv[k][i];
    # il colore j e' ammesso solo se s_j <= w (P1)
    giu = [[[] for _ in l] for l in liv]
    su = [[[] for _ in l] for l in liv]
    arco = {}
    for k in range(1, len(liv)):
        for i in range(len(liv[k])):
            colori = [j for j in range(r) if low[k][i] & bit_s[j]]
            for v in cop[k][i]:
                d = {j: cnf.nuova() for j in colori}
                giu[k][i].append((v, d))
                su[k - 1][v].append(d)
                arco[(k, i, v)] = d
    # h[k][i][j] <-> scende da liv[k][i] un arco di colore j
    h = [[{} for _ in l] for l in liv]
    for k in range(1, len(liv)):
        for i in range(len(liv[k])):
            for j in sorted(set().union(*(d.keys() for _v, d in giu[k][i]))):
                xs = [d[j] for _v, d in giu[k][i] if j in d]
                y = h[k][i][j] = cnf.nuova()
                cnf.aggiungi([-y] + xs)
                for x in xs:
                    cnf.aggiungi([-x, y])
    nx = cnf.nvars
    for k in range(1, len(liv)):
        for i in range(len(liv[k])):
            tutti = []
            for v, d in giu[k][i]:
                cnf.al_piu_uno(list(d.values()))                        # (A)
                tutti.extend(d.values())
                for j, x in d.items():                                  # (F)
                    for t in range(r):
                        if t == j:
                            continue
                        hw, hv = h[k][i].get(t), h[k - 1][v].get(t)
                        if hw and hv:
                            cnf.aggiungi([-x, -hv, hw])
                            cnf.aggiungi([-x, -hw, hv])
                        elif hw:
                            cnf.aggiungi([-x, -hw])
                        elif hv:
                            cnf.aggiungi([-x, -hv])
            cnf.aggiungi(tutti)                                         # (D)
            for j in h[k][i]:                                           # (C)
                cnf.al_piu_uno([d[j] for _v, d in giu[k][i] if j in d])
            # (E) quadrati
            for (v1, d1), (v2, d2) in itertools.combinations(giu[k][i], 2):
                comuni = sorted(set(cop[k - 1][v1]) & set(cop[k - 1][v2])) if k >= 2 else []
                for ci, x1 in d1.items():
                    for cj, x2 in d2.items():
                        if ci == cj:
                            continue
                        cand = []
                        for u in comuni:
                            a, b = arco[(k - 1, v1, u)].get(cj), arco[(k - 1, v2, u)].get(ci)
                            if a and b:
                                cand.append((a, b))
                        if len(cand) == 1:
                            a, b = cand[0]
                            cnf.aggiungi([-x1, -x2, a])
                            cnf.aggiungi([-x1, -x2, b])
                        else:
                            ps = []
                            for a, b in cand:
                                p = cnf.nuova()
                                cnf.aggiungi([-p, a])
                                cnf.aggiungi([-p, b])
                                ps.append(p)
                            cnf.aggiungi([-x1, -x2] + ps)
    for k in range(len(liv) - 1):                                       # (B)
        for v in range(len(liv[k])):
            for j in range(r):
                xs = [d[j] for d in su[k][v] if j in d]
                if len(xs) > 1:
                    cnf.al_piu_uno(xs)
    for i in range(r):                                                  # L(s_i) = e_i
        cnf.aggiungi([giu[1][i][0][1][i]])
    return cnf, giu, nx


def decodifica(liv, giu, vere, r):
    phi = {(0, 0): (0,) * r}
    for k in range(1, len(liv)):
        for i in range(len(liv[k])):
            for v, d in giu[k][i]:
                js = [j for j, x in d.items() if x in vere]
                if js:
                    m = list(phi[(k - 1, v)])
                    m[js[0]] += 1
                    phi[(k, i)] = tuple(m)
                    break
    return phi


def risolvi(cnf, solver, kissat):
    t0 = time.perf_counter()
    if solver == "picosat":
        import pycosat
        sol = pycosat.solve(cnf.clausole(), vars=cnf.nvars)
        vere = None if sol == "UNSAT" else {v for v in sol if v > 0}
        return vere, time.perf_counter() - t0
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {cnf.nvars} {len(cnf)}\n")
        for c in cnf.clausole():
            f.write(" ".join(map(str, c)) + " 0\n")
        nome = f.name
    out = subprocess.run([kissat, "-q", nome], capture_output=True, text=True)
    os.unlink(nome)
    if out.returncode == 20:
        return None, time.perf_counter() - t0
    if out.returncode != 10:
        raise RuntimeError(f"kissat: codice {out.returncode}\n{out.stderr}")
    vere = {int(t) for riga in out.stdout.splitlines() if riga.startswith("v")
            for t in riga.split()[1:] if int(t) > 0}
    return vere, time.perf_counter() - t0


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tipo", default="E6")
    p.add_argument("--lunghezza", type=int, default=10)
    p.add_argument("--processi", type=int, default=os.cpu_count())
    p.add_argument("--solver", choices=["picosat", "kissat"], default="picosat")
    p.add_argument("--kissat", default=None)
    p.add_argument("--solo-cnf", action="store_true", help="costruisce la CNF senza risolverla")
    a = p.parse_args()
    crono = L.Cronometro()
    W = L.gruppo(a.tipo)
    r = W.rank()
    liv = L.livelli(W, a.lunghezza)
    K = len(liv) - 1
    print(f" {a.tipo}, W(<={K}): {sum(map(len, liv))} elementi, solver {a.solver}", flush=True)
    cop = L.coperture(liv, a.processi, 200)
    low, _maschere, offset = L.intervalli(liv, cop)
    crono.fase("coperture di Bruhat")
    cnf, giu, nx = cnf_archi(liv, cop, low, offset, r)
    narchi = sum(len(c) for livello in cop for c in livello)
    crono.fase(f"CNF sugli archi ({L.num(narchi)} coperture)")
    print(f"  CNF: {L.num(cnf.nvars)} variabili, {L.num(len(cnf))} clausole, "
          f"{L.num(len(cnf.lits))} letterali", flush=True)
    if a.solo_cnf:
        return
    kissat =L.trova_kissat(a.kissat) if a.solver == "kissat" else None
    vere, t = risolvi(cnf, a.solver, kissat)
    crono.fase(f"{a.solver}: {'UNSAT' if vere is None else 'SAT'} in {t:.1f} s")
    if vere is not None:
        phi = decodifica(liv, giu, vere, r)
        assert len(phi) == sum(map(len, liv)), "elemento senza codice"
        confrontabili, campionate = L.verifica(liv, low, offset, phi, r, a.processi)
        crono.fase(f"verifica: codice corretto su {L.num(confrontabili)} coppie "
                   f"confrontabili")


if __name__ == "__main__":
    main()
