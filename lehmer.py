#!/usr/bin/env sage-python
"""
Lehmer codes of finite Coxeter groups, in the sense of Definition 2.4 of arXiv:2509.20981:
an injective map L: W -> N^r, r = |S|, with |L(w)| = l(w), whose image is an order ideal and
whose inverse is monotone for the Bruhat order. The program looks for such a code, or proves
that none exists, with the SAT solver kissat.

Method.
  1. Restriction: a code of W restricts to a code of W(<=K) = {w : l(w) <= K}. So if W(<=K)
     has no code, W has none.
  2. Normalization: permuting the coordinates, L(s_i) = e_i.
  3. Cubes (section 4): the codes of W(<=2) are enumerated and grouped into classes under the
     inversion w -> w^{-1} and the automorphisms of the Coxeter graph. One representative per
     class, a "cube", is enough, because the image of a code under a symmetry is a code.
  4. SAT encoding (section 3): for each K, a CNF whose models are the codes of W(<=K); a cube
     adds unit clauses that fix the codes of W(<=2).
  5. Search (section 7): for K = 3, 4, ... every cube still alive is solved on W(<=K). A cube
     UNSAT at level K stays UNSAT at every higher level, since codes restrict. If no cube is
     left, W has no code; if a cube is SAT at K = l(w0), then W(<=K) = W and W has a code.
  6. Extension (section 8), with --extend-from K: the search stops at W(<=K) and the code found
     there is extended one level at a time, keeping the lower levels fixed ("windows"). It can
     only find codes: if it fails, it proves nothing.
Every code found is checked directly against the definition, on all the comparable pairs, and
saved in code_<type>_l<K>.json as {reduced word: vector}.

Usage, with SageMath (and its packages pycosat and numpy) and kissat:
  sage -python lehmer.py --type F4                   # no code: every cube dies by W(<=9)
  sage -python lehmer.py --type D5                   # a code of the whole group
  sage -python lehmer.py --type E7 --processes 16    # no code: every cube dies by W(<=10)
  sage -python lehmer.py --type E6 --part 1/2 --extend-from 21 --max-window 8 --portfolio 2
The outcome of every cube at every level is written in a state file: running the same command
again resumes the computation. Run each computation in its own folder.

This program joins and simplifies the four programs used for the computations of the paper
(lehmer_profondo.py, lehmer_estendi.py, lehmer_archi.py, lehmer_E6_parallelo.py).
"""

import argparse
import array
import contextlib
import glob
import itertools
import json
import math
import multiprocessing
import os
import random
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time

import numpy as np
import pycosat
from sage.all import CartanType, CoxeterGroup, Graph

# Data that the worker processes inherit when they are created (fork); they only read it.
SHARED = {}


# ==============================================================================
# 1. Utilities
# ==============================================================================

def num(n):
    """Integer with spaces as thousands separators."""
    return f"{n:,}".replace(",", " ")


def ram_gb():
    """Installed RAM in GB (Linux and macOS)."""
    try:
        if sys.platform == "darwin":
            return int(subprocess.run(["sysctl", "-n", "hw.memsize"], capture_output=True,
                                      text=True).stdout) / 2**30
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30
    except Exception:
        return 16.0


def peak_gb(who=resource.RUSAGE_SELF):
    """Peak memory of this process, or of its terminated children with RUSAGE_CHILDREN."""
    rss = resource.getrusage(who).ru_maxrss
    return rss / 2**30 if sys.platform == "darwin" else rss / 2**20


def blocks(n, parts):
    """range(n) split into at most `parts` contiguous intervals [a, b)."""
    if n == 0:
        return []
    step = math.ceil(n / max(1, min(parts, n)))
    return [(a, min(a + step, n)) for a in range(0, n, step)]


def in_parallel(function, tasks, nproc):
    """function(*t) for every t in tasks, in nproc processes; the results in order."""
    with multiprocessing.get_context("fork").Pool(nproc) as pool:
        return pool.starmap(function, tasks)


# ==============================================================================
# 2. The group: elements by length, Bruhat covers and intervals
# ==============================================================================

def coxeter_group(type):
    """The Coxeter group of the given Cartan type, for instance "E7" or "H4"."""
    ct = CartanType([type[0], int(type[1:])])
    try:
        return CoxeterGroup(ct, implementation="permutation")
    except Exception:
        return CoxeterGroup(ct, implementation="matrix")


def _covers_block(k, a, b, sample, seed):
    """Lower covers of the elements a, ..., b-1 of level k, as indices in level k-1. A sample
    of them is compared with Sage's bruhat_le."""
    levels = SHARED["levels"]
    pos = {v: j for j, v in enumerate(levels[k - 1])}
    rows = [sorted(pos[v] for v in levels[k][i].bruhat_lower_covers()) for i in range(a, b)]
    rnd = random.Random(seed)
    for t in rnd.sample(range(b - a), min(sample, b - a)):
        w = levels[k][a + t]
        if rows[t] != [j for j, v in enumerate(levels[k - 1]) if v.bruhat_le(w)]:
            raise AssertionError(f"covers different from bruhat_le for {w.reduced_word()}")
    return rows


def _union(masks, indices):
    m = 0
    for j in indices:
        m |= masks[j]
    return m


class Structure:
    """W(<=K), built one level at a time when needed.
      levels[k]   the elements of length k; levels[1] follows the index set, so that
                  s_i = levels[1][i];
      cov[k][i]   the lower covers of levels[k][i], as indices in levels[k-1];
      low[k][i]   the interval [e, levels[k][i]] as a bitmask on the global indices: v <= w if
                  and only if the bit of v is set in low of w;
      offset[k]   the global index of levels[k][0]; positions[n] = (k, i) for the global
                  index n.
    """

    def __init__(self, W, nproc):
        self.W, self.r, self.nproc = W, W.rank(), nproc
        self.levels, self.offset, self.positions = [[W.one()]], [0, 1], [(0, 0)]
        self.cov, self.low = [[]], [[1]]

    def compute_up_to(self, K):
        """Elements, covers and intervals up to level K (only the missing ones)."""
        simple, index_set = self.W.simple_reflections(), list(self.W.index_set())
        while len(self.levels) <= K:
            seen, new = set(), []                 # the next level, breadth first
            for w in self.levels[-1]:
                for i in index_set:
                    if not w.has_right_descent(i):
                        u = w * simple[i]
                        if u not in seen:
                            seen.add(u)
                            new.append(u)
            if not new:
                raise ValueError(f"W has no elements of length {len(self.levels)}")
            k = len(self.levels)
            self.levels.append(new)
            self.positions.extend((k, i) for i in range(len(new)))
            self.offset.append(self.offset[-1] + len(new))
            SHARED["levels"] = self.levels
            tasks = [(k, a, b, max(1, 200 * (b - a) // len(new)), 1000 * k + a)
                     for a, b in blocks(len(new), 2 * self.nproc)]
            rows = [x for block in in_parallel(_covers_block, tasks, self.nproc)
                    for x in block]
            self.cov.append(rows)
            self.low.append([(1 << (self.offset[k] + i)) | _union(self.low[k - 1], rows[i])
                             for i in range(len(new))])

    def cnf(self, K):
        """The CNF of W(<=K) (section 3)."""
        self.compute_up_to(K)
        return cnf_edges(self.levels[:K + 1], self.cov[:K + 1], self.low[:K + 1], self.offset,
                         self.r)


# ==============================================================================
# 3. The SAT encoding on the edges of the Bruhat graph
# ==============================================================================

class CNF:
    """Clauses stored in one array of literals, with the end position of each clause."""

    def __init__(self):
        self.nvars, self.lits, self.ends = 0, array.array("i"), array.array("q")

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        self.lits.extend(clause)
        self.ends.append(len(self.lits))

    def at_most_one(self, lits):
        """At most one of lits is true: all pairs up to 6 literals, then Sinz's encoding."""
        n = len(lits)
        if n <= 6:
            for a, b in itertools.combinations(lits, 2):
                self.add((-a, -b))
            return
        s = [self.new_var() for _ in range(n - 1)]
        self.add((-lits[0], s[0]))
        for i in range(1, n - 1):
            self.add((-lits[i], s[i]))
            self.add((-s[i - 1], s[i]))
            self.add((-lits[i], -s[i - 1]))
        self.add((-lits[n - 1], -s[n - 2]))

    def clauses(self):
        start = 0
        for end in self.ends:
            yield self.lits[start:end]
            start = end

    def __len__(self):
        return len(self.ends)


def cnf_edges(levels, cov, low, offset, r):
    """The CNF whose models are the normalized codes of W(<=K), K = len(levels) - 1.

    Write v <. w when v is covered by w. With L(s_i) = e_i, a code is the same as a coloring of
    some covers v <. w with colors j in {0, ..., r-1}, meaning L(w) = L(v) + e_j, such that
      (A) every edge has at most one color;
      (B) at most one edge of each color goes up from every element;
      (C) at most one edge of each color arrives from below at every element;
      (D) every w != e has at least one colored edge going down;
      (E) squares: if v1 <. w has color i and v2 <. w has color j, with i != j, there is u
          covered by v1 and by v2 with u <. v1 of color j and u <. v2 of color i;
      (F) if v <. w has color j, the colors below w are those below v plus j.
    A code gives the coloring: for every j in the support of L(w), color the edge
    L^{-1}(L(w) - e_j) <. w with j. Conversely, by induction on the length: (E) makes
    L(w) = L(v) + e_j independent of the chosen edge, (F) says that the colors below w are the
    support of L(w), so the image is an ideal and L^{-1} is monotone, and (B) gives injectivity
    (two elements with the same code m go down, with a color j of the support, to elements
    with code m - e_j, which by induction coincide and would have two edges of color j going
    up). Color j is allowed below w only if s_j <= w, since e_j <= L(w) forces s_j <= w.

    Returns the CNF; down[k][i] = [(v, {color: variable})] for the edges v <. levels[k][i];
    and nx, the number of variables of the edges and of the h below (the others are auxiliary).
    """
    bit_s = [1 << (offset[1] + j) for j in range(r)]
    cnf = CNF()
    down = [[[] for _ in level] for level in levels]
    up = [[[] for _ in level] for level in levels]
    edge = {}
    for k in range(1, len(levels)):
        for i in range(len(levels[k])):
            colors = [j for j in range(r) if low[k][i] & bit_s[j]]        # s_j <= w
            for v in cov[k][i]:
                d = {j: cnf.new_var() for j in colors}
                down[k][i].append((v, d))
                up[k - 1][v].append(d)
                edge[(k, i, v)] = d
    # h[k][i][j] <-> an edge of color j goes down from levels[k][i]
    h = [[{} for _ in level] for level in levels]
    for k in range(1, len(levels)):
        for i in range(len(levels[k])):
            for j in sorted(set().union(*(d.keys() for _v, d in down[k][i]))):
                xs = [d[j] for _v, d in down[k][i] if j in d]
                y = h[k][i][j] = cnf.new_var()
                cnf.add([-y] + xs)
                for x in xs:
                    cnf.add([-x, y])
    nx = cnf.nvars
    for k in range(1, len(levels)):
        for i in range(len(levels[k])):
            all_edges = []
            for v, d in down[k][i]:
                cnf.at_most_one(list(d.values()))                         # (A)
                all_edges.extend(d.values())
                for j, x in d.items():                                    # (F)
                    for t in range(r):
                        if t == j:
                            continue
                        hw, hv = h[k][i].get(t), h[k - 1][v].get(t)
                        if hw and hv:
                            cnf.add([-x, -hv, hw])
                            cnf.add([-x, -hw, hv])
                        elif hw:
                            cnf.add([-x, -hw])
                        elif hv:
                            cnf.add([-x, -hv])
            cnf.add(all_edges)                                            # (D)
            for j in h[k][i]:                                             # (C)
                cnf.at_most_one([d[j] for _v, d in down[k][i] if j in d])
            for (v1, d1), (v2, d2) in itertools.combinations(down[k][i], 2):   # (E)
                common = sorted(set(cov[k - 1][v1]) & set(cov[k - 1][v2])) if k >= 2 else []
                for ci, x1 in d1.items():
                    for cj, x2 in d2.items():
                        if ci == cj:
                            continue
                        cand = []
                        for u in common:
                            a, b = edge[(k - 1, v1, u)].get(cj), edge[(k - 1, v2, u)].get(ci)
                            if a and b:
                                cand.append((a, b))
                        if len(cand) == 1:
                            a, b = cand[0]
                            cnf.add([-x1, -x2, a])
                            cnf.add([-x1, -x2, b])
                        else:
                            ps = []
                            for a, b in cand:
                                p = cnf.new_var()
                                cnf.add([-p, a])
                                cnf.add([-p, b])
                                ps.append(p)
                            cnf.add([-x1, -x2] + ps)
    for k in range(len(levels) - 1):                                      # (B)
        for v in range(len(levels[k])):
            for j in range(r):
                xs = [d[j] for d in up[k][v] if j in d]
                if len(xs) > 1:
                    cnf.at_most_one(xs)
    for i in range(r):                                                    # L(s_i) = e_i
        cnf.add([down[1][i][0][1][i]])
    return cnf, down, nx


def literals(S, cube, down):
    """Unit literals that fix the codes of the first len(cube) elements (in the order of the
    global index): the edge v <. w has color j if and only if L(w) = L(v) + e_j. Elements
    beyond the CNF are ignored: the cube becomes wider, and an UNSAT stays valid. None if the
    cube contradicts the edges of the CNF."""
    lits = []
    for n in range(1, min(len(cube), S.offset[len(down)])):
        k, i = S.positions[n]
        m = cube[n]
        for v, d in down[k][i]:
            mv = cube[S.offset[k - 1] + v]
            diff = [a - b for a, b in zip(m, mv)]
            j = diff.index(1) if sorted(diff) == [0] * (S.r - 1) + [1] else None
            if j is not None and j not in d:
                return None
            lits.extend(x if c == j else -x for c, x in d.items())
    return lits


def _dimacs_block(c0, c1, path):
    """Writes the clauses c0, ..., c1-1 of SHARED["cnf"] in DIMACS, without the header."""
    cnf = SHARED["cnf"]
    ends = np.frombuffer(cnf.ends, dtype=np.int64)
    a = int(ends[c0 - 1]) if c0 else 0
    lits = np.frombuffer(cnf.lits, dtype=np.int32)[a:int(ends[c1 - 1])]
    with_zeros = np.insert(lits, ends[c0:c1] - a, 0)
    # " 0 " only occurs at the end of a clause: no literal is 0 and no clause is empty
    text = " ".join(map(str, with_zeros.tolist())).replace(" 0 ", " 0\n") + "\n"
    with open(path, "w") as f:
        f.write(text)


def write_dimacs(cnf, folder, nproc):
    """The CNF in DIMACS, in numbered parts written in parallel; returns the parts."""
    SHARED["cnf"] = cnf
    tasks = [(c0, c1, os.path.join(folder, f"part_{n:04d}.cnf"))
             for n, (c0, c1) in enumerate(blocks(len(cnf), 8 * nproc))]
    in_parallel(_dimacs_block, tasks, nproc)
    del SHARED["cnf"]
    return [path for _c0, _c1, path in tasks]


# ==============================================================================
# 4. The codes of W(<=2) and their classes under the symmetries
# ==============================================================================

def codes_level2(S):
    """All the normalized codes of W(<=2), as lists of vectors in the order of the global
    index: the models of the CNF of W(<=2), enumerated with pycosat (each model found is
    excluded by a clause on the edge variables)."""
    cnf, down, _nx = S.cnf(2)
    clauses, nvars = [list(c) for c in cnf.clauses()], cnf.nvars
    edges = [x for k in (1, 2) for i in range(len(S.levels[k])) for _v, d in down[k][i]
             for x in d.values()]
    codes, excluded = [], []
    while True:
        solution = pycosat.solve(clauses + excluded, vars=nvars)
        if solution == "UNSAT":
            return codes
        true_vars = {v for v in solution if v > 0}
        phi = decode_solution(S.levels[:3], down, true_vars, S.r)
        codes.append([list(phi[S.positions[n]]) for n in range(S.offset[3])])
        excluded.append([-x if x in true_vars else x for x in edges])


def coxeter_automorphisms(W):
    """The automorphisms of the Coxeter graph (with the labels m_ij), as dictionaries."""
    I = list(W.index_set())
    M = W.coxeter_matrix()
    edges = [(I[a], I[b], M[I[a], I[b]]) for a in range(len(I)) for b in range(a + 1, len(I))
             if M[I[a], I[b]] != 2]
    graph = Graph([I, edges], format="vertices_and_edges")
    return [{i: g(i) for i in I} for g in graph.automorphism_group(edge_labels=True)]


def classes(S, codes):
    """The classes of the codes of W(<=2) under the symmetries (g, inv): g an automorphism of
    the Coxeter graph, inv the inversion w -> w^{-1}. Both preserve lengths and the Bruhat
    order, so the image of a code of W under a symmetry is a code of W: if no code extends
    the representative of a class, none extends the others. Returns the representatives (the
    smallest code of each class) and the order of the group of symmetries."""
    W, r, I = S.W, S.r, list(S.W.index_set())
    pos = {S.levels[k][i]: S.offset[k] + i for k in range(3) for i in range(len(S.levels[k]))}
    words = [S.levels[k][i].reduced_word() for (k, i) in S.positions[:S.offset[3]]]
    symmetries = [(g, inv) for g in coxeter_automorphisms(W) for inv in (False, True)]

    def apply_symmetry(code, g, inv):
        new = [None] * len(code)
        for n, word in enumerate(words):
            p = [g[s] for s in word]
            w2 = W.from_reduced_word(p[::-1] if inv else p)
            m2 = [0] * r
            for t in range(r):
                m2[I.index(g[I[t]])] = code[n][t]
            new[pos[w2]] = m2
        return new

    all_codes = {json.dumps(c) for c in codes}
    representatives, seen = [], set()
    for c in codes:
        if json.dumps(c) in seen:
            continue
        orbit = {json.dumps(apply_symmetry(c, g, inv)) for g, inv in symmetries}
        assert orbit <= all_codes, "the image of a code under a symmetry is not a code"
        seen |= orbit
        representatives.append(json.loads(min(orbit)))
    return representatives, len(symmetries)


# ==============================================================================
# 5. kissat
# ==============================================================================

# Configurations for --portfolio N: the first N are used.
CONFIGURATIONS = [[], ["--sat"], ["--unsat"]] + [[f"--seed={s}"] for s in range(1, 14)]


def find_kissat(given):
    candidates = [given] if given else (
        [shutil.which("kissat")]
        + sorted(glob.glob(os.path.expanduser("~/solver/kissat*/build/kissat"))))
    for c in candidates:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return os.path.abspath(c)
    raise SystemExit("kissat not found: give it with --kissat /path/to/kissat")


def _die_with_parent():
    """Run in the child before kissat: on Linux kissat is killed if its parent dies."""
    if sys.platform.startswith("linux"):
        import ctypes
        ctypes.CDLL(None).prctl(1, 9)       # PR_SET_PDEATHSIG = 1, SIGKILL = 9


def _feed(proc, header, parts):
    """Writes to kissat's stdin the header with the unit clauses, then the DIMACS parts."""
    try:
        proc.stdin.write(header)
        for part in parts:
            with open(part, "rb") as f:
                shutil.copyfileobj(f, proc.stdin, 1 << 24)
    except (BrokenPipeError, ValueError, OSError):
        pass                                # kissat stopped: another one already answered
    finally:
        try:
            proc.stdin.close()
        except (BrokenPipeError, ValueError, OSError):
            pass


def run_kissat(lits):
    """kissat on the CNF of the current level (the DIMACS files in SHARED) plus the unit
    clauses lits. With --portfolio N, N kissat run with the first N CONFIGURATIONS and the
    first answer wins. Returns (outcome, true variables if SAT, seconds, peak memory in GB,
    configuration)."""
    header = (f"p cnf {SHARED['nvars']} {SHARED['nclauses'] + len(lits)}\n"
              + "".join(f"{l} 0\n" for l in lits)).encode()
    t0 = time.perf_counter()
    with contextlib.ExitStack() as stack:
        runs = []
        for conf in CONFIGURATIONS[:SHARED["portfolio"]]:
            out = stack.enter_context(tempfile.TemporaryFile(dir=SHARED["folder"]))
            err = stack.enter_context(tempfile.TemporaryFile(dir=SHARED["folder"]))
            proc = subprocess.Popen([SHARED["kissat"], "-q", *SHARED["options"], *conf],
                                    stdin=subprocess.PIPE, stdout=out, stderr=err,
                                    preexec_fn=_die_with_parent)
            writer = threading.Thread(target=_feed, args=(proc, header, SHARED["parts"]),
                                      daemon=True)
            writer.start()
            runs.append((conf, proc, out, err, writer))
        winner = None                       # exit code 10 = SAT, 20 = UNSAT
        while winner is None and any(proc.poll() is None for _c, proc, *_ in runs):
            time.sleep(0.05)
            winner = next((run for run in runs if run[1].poll() in (10, 20)), None)
        winner = winner or next((run for run in runs if run[1].poll() in (10, 20)), None)
        for _c, proc, *_ in runs:           # stop the other kissat of the portfolio
            if proc.poll() is None:
                proc.kill()
        for _c, proc, _o, _e, writer in runs:
            proc.wait()
            writer.join()
        t, mem = time.perf_counter() - t0, peak_gb(resource.RUSAGE_CHILDREN)
        if winner is None:
            conf, proc, _o, err, _w = runs[0]
            err.seek(0)
            return ("ERROR", f"kissat {' '.join(conf)} exited with code {proc.returncode}: "
                    + err.read()[-2000:].decode(errors="replace"), t, mem, "")
        conf, proc, out, _e, _w = winner
        if proc.returncode == 20:
            return ("UNSAT", None, t, mem, " ".join(conf) or "default")
        out.seek(0)
        true_vars = [v for line in out.read().decode().splitlines() if line.startswith("v ")
                     for v in map(int, line.split()[1:]) if 0 < v <= SHARED["nx"]]
        return ("SAT", true_vars, t, mem, " ".join(conf) or "default")


@contextlib.contextmanager
def formula(S, K, a, kissat):
    """Writes the CNF of W(<=K) in DIMACS, once, and prepares SHARED for run_kissat; yields the
    edges `down` and the size of the CNF. The files are deleted at the end."""
    cnf, down, nx = S.cnf(K)
    folder = tempfile.mkdtemp(prefix=f"lehmer_{a.type}_l{K}_", dir=a.cnf_dir)
    try:
        parts = write_dimacs(cnf, folder, a.processes)
        SHARED.update(nvars=cnf.nvars, nclauses=len(cnf), parts=parts, folder=folder, nx=nx,
                      kissat=kissat, options=a.kissat_options.split(),
                      portfolio=max(1, a.portfolio))
        size = (cnf.nvars, len(cnf), len(cnf.lits))
        del cnf                             # kissat reads the files: free the memory
        yield down, size
    finally:
        shutil.rmtree(folder, ignore_errors=True)


# ==============================================================================
# 6. Decoding, checking and saving a code
# ==============================================================================

def decode_solution(levels, down, true_vars, r):
    """The code {(k, i): vector} of a model: L(e) = 0 and, going up, L(w) = L(v) + e_j for the
    first colored edge v <. w below w, of color j."""
    phi = {(0, 0): (0,) * r}
    for k in range(1, len(levels)):
        for i in range(len(levels[k])):
            for v, d in down[k][i]:
                js = [j for j, x in d.items() if x in true_vars]
                if js:
                    m = list(phi[(k - 1, v)])
                    m[js[0]] += 1
                    phi[(k, i)] = tuple(m)
                    break
    return phi


def _check_block(a, b, sample, seed):
    """For the elements a, ..., b-1 and every element w of the same or higher level: if
    L(u) <= L(w) then u <= w, read from the interval [e, w]. A sample of the comparable pairs
    is checked again with bruhat_le. Returns the number of comparable pairs."""
    E, vec, low, offset, levels = (SHARED[x] for x in ("E", "vec", "low", "offset", "levels"))
    comparable, sampled, rnd = 0, [], random.Random(seed)
    for ia in range(a, b):
        ka, i = E[ia]
        pa, bit = vec[ia], 1 << (offset[ka] + i)
        for ib in range(offset[ka], len(E)):
            if all(x <= y for x, y in zip(pa, vec[ib])):
                kb, j = E[ib]
                if not low[kb][j] & bit:
                    raise AssertionError(f"the inverse is not monotone on {E[ia]}, {E[ib]}")
                comparable += 1
                if len(sampled) < sample:
                    sampled.append((ia, ib))
                elif rnd.random() < 0.01:
                    sampled[rnd.randrange(sample)] = (ia, ib)
    for ia, ib in sampled:
        u, w = levels[E[ia][0]][E[ia][1]], levels[E[ib][0]][E[ib][1]]
        if not u.bruhat_le(w):
            raise AssertionError("bruhat_le contradicts the computed intervals")
    return comparable, len(sampled)


def check(S, K, phi, nproc):
    """Checks that phi is a Lehmer code of W(<=K), directly from Definition 2.4: injective,
    |L(w)| = l(w), the image is an order ideal, and L(u) <= L(w) implies u <= w for all the
    pairs. Returns the number of comparable pairs and of those checked with bruhat_le."""
    E = S.positions[:S.offset[K + 1]]
    vec = [phi[e] for e in E]
    assert len(set(vec)) == len(E), "not injective"
    assert all(sum(vec[n]) == E[n][0] for n in range(len(E))), "not rank-preserving"
    image = set(vec)
    for m in image:
        for j in range(S.r):
            if m[j] and m[:j] + (m[j] - 1,) + m[j + 1:] not in image:
                raise AssertionError("the image is not an order ideal")
    SHARED.update(E=E, vec=vec, low=S.low[:K + 1], offset=S.offset, levels=S.levels[:K + 1])
    results = in_parallel(_check_block, [(a, b, 200, a) for a, b in blocks(len(E), 4 * nproc)],
                          nproc)
    return sum(c for c, _s in results), sum(s for _c, s in results)


def code_file(a, K):
    return f"code_{a.type}_l{K}{a.suffix}.json"


def save_code(S, phi, name):
    """Saves a code {(k, i): vector} as {reduced word: vector}, the identity being "e". A
    temporary file first, so that a reader never finds a half-written file."""
    with open(name + ".tmp", "w") as f:
        json.dump({" ".join(map(str, S.levels[k][i].reduced_word())) or "e": list(m)
                   for (k, i), m in sorted(phi.items())}, f, indent=0)
    os.replace(name + ".tmp", name)


def load_code(S, name):
    """Reads a saved code: returns its level K and its vectors in the order of the global
    index (the code must cover all of W(<=K))."""
    with open(name) as f:
        data = json.load(f)
    K = max(0 if word == "e" else len(word.split()) for word in data)
    S.compute_up_to(K)
    pos = {S.levels[k][i]: (k, i) for k in range(K + 1) for i in range(len(S.levels[k]))}
    phi = {}
    for word, m in data.items():
        w = S.W.one() if word == "e" else S.W.from_reduced_word([int(x) for x in word.split()])
        phi[pos[w]] = list(m)
    assert len(phi) == S.offset[K + 1], f"{name} does not cover all of W(<={K})"
    return K, [phi[S.positions[n]] for n in range(S.offset[K + 1])]


def found_code(S, K, down, true_vars, a):
    """Decodes a model on W(<=K), checks the code and saves it; returns the vectors."""
    phi = decode_solution(S.levels[:K + 1], down, set(true_vars), S.r)
    assert len(phi) == S.offset[K + 1], "element without a code"
    comparable, sampled = check(S, K, phi, a.processes)
    save_code(S, phi, code_file(a, K))
    print(f"  code on W(<={K}) checked on {num(comparable)} comparable pairs ({sampled} also "
          f"with bruhat_le), saved in {code_file(a, K)}", flush=True)
    return [list(phi[S.positions[n]]) for n in range(S.offset[K + 1])]


def ensure_code(S, K, cube, a, kissat):
    """The file with the code of a cube SAT at W(<=K); after a resume it may be missing, and
    then the cube is solved once more."""
    if not os.path.exists(code_file(a, K)):
        with formula(S, K, a, kissat) as (down, _size):
            outcome, data, *_ = run_kissat(literals(S, cube, down))
            assert outcome == "SAT", f"the cube is {outcome} on W(<={K})"
            found_code(S, K, down, data, a)
    return code_file(a, K)


# ==============================================================================
# 7. The search, level by level
# ==============================================================================

class State:
    """The outcome of every cube at every level, one JSON line each after a header line.
    Running the same command again, what is already in the file is not computed again."""

    def __init__(self, path, header):
        self.path, self.outcomes = path, {}
        if not os.path.exists(path):
            with open(path, "w") as f:
                f.write(json.dumps({"header": header}) + "\n")
            return
        with open(path) as f:
            lines = f.read().splitlines()
        if json.loads(lines[0]).get("header") != header:
            raise SystemExit(f"{path} belongs to another search: {lines[0]} "
                             "(use another --state)")
        for line in lines[1:]:
            try:
                e = json.loads(line)
            except ValueError:              # a half-written last line
                continue
            self.outcomes[(e["K"], json.dumps(e["cube"]))] = e["outcome"]

    def get(self, K, cube):
        return self.outcomes.get((K, json.dumps(cube)))

    def write(self, K, cube, outcome, t):
        self.outcomes[(K, json.dumps(cube))] = outcome
        with open(self.path, "a") as f:
            f.write(json.dumps({"K": K, "cube": cube, "outcome": outcome, "t": round(t, 1)})
                    + "\n")


def _solve(task):
    n, lits = task
    return n, run_kissat(lits)


def solve_level(S, K, todo, state, a, kissat):
    """Solves the cubes of todo on W(<=K), several kissat at a time, and records the outcomes.
    The first code found is checked against the definition and saved."""
    t0 = time.perf_counter()
    with formula(S, K, a, kissat) as (down, (nvars, nclauses, nlits)):
        port = max(1, a.portfolio)
        estimate = 2.0 * (0.6 + 16 * nlits / 2**30)     # GB for one kissat, measured on E6
        if a.sat_processes:
            nsat = max(1, a.sat_processes // port)
        else:
            free = ram_gb() - peak_gb() - 3.0
            nsat = max(1, min(a.processes // port, int(free // max(estimate * port, 0.1))))
        print(f"\n W(<={K}): {num(S.offset[K + 1])} elements, CNF {num(nvars)} variables, "
              f"{num(nclauses)} clauses, {num(nlits)} literals; {len(todo)} cubes, "
              f"{nsat} at a time with {port} kissat each (estimate {estimate:.1f} GB each)",
              flush=True)
        tasks = []
        for n, cube in enumerate(todo):
            lits = literals(S, cube, down)
            if lits is None:
                state.write(K, cube, "UNSAT", 0.0)
            else:
                tasks.append((n, lits))
        witness = None
        with multiprocessing.get_context("fork").Pool(nsat) as pool:
            for done, (n, result) in enumerate(pool.imap_unordered(_solve, tasks), 1):
                outcome, data, t, mem, conf = result
                if outcome == "ERROR":
                    raise RuntimeError(data)
                state.write(K, todo[n], outcome, t)
                if outcome == "SAT" and witness is None:
                    witness = data
                won = f", won by kissat {conf}" if port > 1 else ""
                print(f"    W(<={K}) cube {done:>4}/{len(tasks)}: {outcome:<5} "
                      f"in {t:8.1f} s   (kissat memory {mem:4.1f} GB{won})", flush=True)
        if witness is not None:             # every SAT gives a code: check one of them
            found_code(S, K, down, witness, a)
    print(f"  W(<={K}) solved in {time.perf_counter() - t0:.1f} s", flush=True)


def search(S, cubes, state, a, kissat, stop):
    """Level by level from W(<=3) to W(<=stop): returns the last level solved and the cubes
    alive there (none if every cube is UNSAT)."""
    K, alive = 3, cubes
    while True:
        todo = [c for c in alive if state.get(K, c) is None]
        if todo:
            solve_level(S, K, todo, state, a, kissat)
        survivors = [c for c in alive if state.get(K, c) == "SAT"]
        print(f"  W(<={K}): {len(alive) - len(survivors)} UNSAT, {len(survivors)} SAT"
              + ("" if todo else " (from the state file)"), flush=True)
        if not survivors or K == stop:
            return K, survivors
        K, alive = K + 1, survivors


# ==============================================================================
# 8. The extension by windows
# ==============================================================================

def extend(S, a, kissat, Kmax):
    """From the highest code saved at a level >= --extend-from up to W(<=Kmax), one level at a
    time. With window f the codes of W(<=K+1-f) stay fixed and kissat chooses the others; if a
    window is UNSAT the next one is tried, up to --max-window. With W(<=0) fixed nothing is
    fixed (L(e) = 0 anyway): an UNSAT there proves that W(<=K+1) has no code. Returns the level
    reached and whether such a proof was found."""
    saved = []
    for name in glob.glob(f"code_{a.type}_l*{a.suffix}.json"):
        m = re.fullmatch(rf"code_{a.type}_l(\d+){re.escape(a.suffix)}\.json", name)
        if m and int(m.group(1)) >= a.extend_from:
            saved.append(int(m.group(1)))
    K, cube = load_code(S, code_file(a, max(saved)))
    print(f"\n Extension from {code_file(a, K)}", flush=True)
    while K < Kmax:
        K1, found, no_code = K + 1, None, False
        with formula(S, K1, a, kissat) as (down, (nvars, nclauses, _nlits)):
            print(f"\n W(<={K1}): {num(S.offset[K1 + 1])} elements, "
                  f"CNF {num(nvars)} variables, {num(nclauses)} clauses", flush=True)
            for f in range(1, a.max_window + 1):
                fixed_up_to = K1 - f            # the codes of W(<=K1-f) stay fixed
                if fixed_up_to < 0:
                    break
                lits = literals(S, cube[:S.offset[fixed_up_to + 1]], down)
                outcome, data, t, mem, _conf = (run_kissat(lits) if lits is not None
                                                else ("UNSAT", None, 0.0, 0.0, ""))
                print(f"    W(<={K1}) window {f} (fixed W(<={fixed_up_to})): {outcome:<5} in "
                      f"{t:8.1f} s   (kissat memory {mem:4.1f} GB)", flush=True)
                if outcome == "ERROR":
                    raise RuntimeError(data)
                no_code = outcome == "UNSAT" and fixed_up_to == 0
                if outcome == "SAT":
                    found = data
                    break
            if found is None:
                return K, no_code
            cube = found_code(S, K1, down, found, a)
        K = K1
    return K, False


# ==============================================================================
# 9. Main
# ==============================================================================

def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--type", required=True, help="Cartan type, for instance E7, H4, D5")
    p.add_argument("--processes", type=int, default=os.cpu_count(),
                   help="processes for the covers, the DIMACS files and the checks "
                        "(default: all the cores)")
    p.add_argument("--sat-processes", type=int, default=None,
                   help="kissat in parallel (default: based on RAM and cores)")
    p.add_argument("--portfolio", type=int, default=1,
                   help="kissat per cube with different configurations (default, --sat, "
                        "--unsat, then seeds): the first answer wins")
    p.add_argument("--part", default=None,
                   help="i/n: only one class out of n, starting from the i-th, to split the "
                        "work among machines (each with its own state file)")
    p.add_argument("--last-level", type=int, default=None,
                   help="stop the search at W(<=K) (default: the longest element)")
    p.add_argument("--extend-from", type=int, default=None,
                   help="stop the search at W(<=K) and extend the code found there")
    p.add_argument("--max-window", type=int, default=6, help="widest window of the extension")
    p.add_argument("--state", default=None, help="state file (default: state_<type>.jsonl)")
    p.add_argument("--kissat", default=None, help="kissat executable")
    p.add_argument("--kissat-options", default="", help="more options for kissat")
    p.add_argument("--cnf-dir", default=".",
                   help="where to write the DIMACS files (a local disk)")
    a = p.parse_args()
    kissat = find_kissat(a.kissat)
    os.makedirs(a.cnf_dir, exist_ok=True)
    t0 = time.perf_counter()
    W = coxeter_group(a.type)
    S = Structure(W, a.processes)
    Kmax = W.long_element().length()
    if Kmax < 3:
        raise SystemExit(f"l(w0) = {Kmax}: the codes of W(<=2) are already codes of {a.type}")
    stop = min(k for k in (Kmax, a.last_level, a.extend_from) if k)
    if stop < 3:
        raise SystemExit("--last-level and --extend-from must be at least 3")
    print("=" * 78)
    print(f" Lehmer codes of {a.type} (Definition 2.4): search up to W(<={stop})"
          + (f", then extension up to W(<={Kmax}) = {a.type}" if stop == a.extend_from < Kmax
             else ""))
    print("=" * 78, flush=True)
    codes = codes_level2(S)
    cubes, order = classes(S, codes)
    print(f"  codes on W(<=2): {len(codes)}; symmetry group of order {order}: "
          f"{len(cubes)} classes, one cube per class", flush=True)
    a.suffix = ""
    if a.part:
        i, n = map(int, a.part.split("/"))
        assert 1 <= i <= n, "--part i/n with 1 <= i <= n"
        cubes, a.suffix = cubes[i - 1::n], f"_part{i}of{n}"
        print(f"  part {i} of {n}: {len(cubes)} cubes", flush=True)
    state = State(a.state or f"state_{a.type}{a.suffix}.jsonl",
                  {"type": a.type, "classes": len(cubes), "part": a.part})

    K, survivors = search(S, cubes, state, a, kissat, stop)
    extended, no_code = False, False
    if survivors and K == a.extend_from < Kmax:
        ensure_code(S, K, survivors[0], a, kissat)
        extended = True
        K, no_code = extend(S, a, kissat, Kmax)

    print("\n" + "=" * 78 + "\n ANSWER\n" + "=" * 78)
    if not survivors and a.part:
        print(f" Part {a.part}: every cube of this part is UNSAT on W(<={K}). To conclude "
              f"that {a.type} has no codes, the other parts are needed too.")
    elif not survivors:
        print(f" Every cube is UNSAT on W(<={K}): W(<={K}) has no Lehmer code, so "
              f"{a.type} has NO Lehmer code (Definition 2.4).")
    elif no_code:
        print(f" With nothing fixed, W(<={K + 1}) is UNSAT: it has no Lehmer code, so "
              f"{a.type} has NO Lehmer code (Definition 2.4).")
    elif K == Kmax:
        name = ensure_code(S, K, survivors[0], a, kissat)
        print(f" W(<={K}) is all of {a.type}: {a.type} HAS Lehmer codes (Definition 2.4). "
              f"A code, checked on all the comparable pairs, is in {name}.")
    elif extended:
        print(f" Stopped at W(<={K}): the code in {code_file(a, K)} does not extend to "
              f"W(<={K + 1}) with windows up to {a.max_window}. This does not exclude "
              "other codes.")
    else:
        print(f" Reached W(<={K}) with {len(survivors)} cubes alive: no conclusion.")
    print(f"\n Total time {(time.perf_counter() - t0) / 60:.1f} min. State in {state.path}.")


if __name__ == "__main__":
    main()
