# Lehmer codes of finite Coxeter groups

`lehmer.py` looks for a Lehmer code of a finite Coxeter group, or proves that none exists, with
the SAT solver [kissat](https://github.com/arminbiere/kissat).

Let (W, S) be a finite Coxeter system of rank r. A Lehmer code, in the sense of Definition 2.4 of
[arXiv:2509.20981](https://arxiv.org/abs/2509.20981), is an injective map L: W → ℕ^r such that

- |L(w)| = ℓ(w) for every w in W;
- the image of L is an order ideal of ℕ^r;
- the inverse map, from the image to W with the Bruhat order, is order preserving.

## Results

| Type | Lehmer code | Reason |
|---|---|---|
| E6 | yes | explicit code on the whole group |
| F4, H4 | no | no code on the elements of length ≤ 9 |
| E7 | no | no code on the elements of length ≤ 10 |
| E8 | no | E7 is a parabolic subgroup of E8 |

The results for E6 and E7 were first obtained with four earlier programs
(in `original_programs`), which `lehmer.py` joins
and simplifies, keeping the same method. `lehmer.py` has been compared with them on A3, A4, B4,
D4, F4 and H4 (same outcomes level by level) and on D5 (same codes, with `--extend-from 4`). The
long computations for E6 and E7 have not yet been repeated with this version.

## Requirements

- Linux or macOS
- [SageMath](https://www.sagemath.org) (tested with 10.9), with the package `pycosat`:
  `sage -pip install pycosat`
- [kissat](https://github.com/arminbiere/kissat) (tested with 4.0.4). The program looks for it in
  the `PATH`; otherwise give its position with `--kissat /path/to/kissat`

## Usage

```bash
sage -python lehmer.py --type F4                   # no code
sage -python lehmer.py --type D5 --extend-from 4   # a code of the whole group
sage -python lehmer.py --type E7 --processes 16    # no code (long)
sage -python lehmer.py --type E6 --part 1/2 --extend-from 21 --max-window 8 --portfolio 2   # (very long)
```

F4 takes a few minutes at most on a laptop. E7 and E6 need a server: with the earlier programs, E7
took a few hours and E6 several days, with about 10 GB of memory for each kissat process.

`sage -python lehmer.py --help` lists all the options.

## Output

- The answer is printed at the end: the group has a code, has none, or no conclusion.
- `code_<type>_l<K>.json` contains a code of the elements of length ≤ K, as
  `{reduced word: vector}`. Every saved code has been checked directly against the definition, on
  all the comparable pairs.
- `state_<type>.jsonl` records the outcomes: running the same command again resumes the
  computation. Run each computation in its own folder.

## Method

1. A code of W restricts to a code of W(≤K), the elements of length at most K. So if W(≤K) has no
   code, W has none.
2. The codes of W(≤2) are listed up to symmetry (inversion and automorphisms of the Coxeter graph).
3. For K = 3, 4, …, kissat decides which of them extend to W(≤K). If none does, W has no code.
4. With `--extend-from K`, a code of W(≤K) is extended one level at a time, keeping the lower
   levels fixed. This step can find a code, but its failure does not prove that none exists.

The details, including the SAT encoding, are in the comments of `lehmer.py`.

## Original programs

The folder `original_programs` contains the four programs, with comments and options in Italian,
used for the computations on E6 and E7. They must stay in the same folder, because they import
each other.

| File | Content |
|---|---|
| `lehmer_profondo.py` | search level by level (E7, and E6 up to length 21) |
| `lehmer_estendi.py` | extension of a code level by level (E6, from length 21 to the whole group) |
| `lehmer_archi.py` | SAT encoding on the edges of the Bruhat graph |
| `lehmer_E6_parallelo.py` | construction of the group, checks and other common functions |

`lehmer_profondo.py` is the version used for E7. The computations for E6 used slightly earlier
versions of this file, with the same search method.

## Citation

See `CITATION.cff`, or the button "Cite this repository" on GitHub.

## Acknowledgements

The computations for E6 and E7 with the original programs were carried out on the servers of the
Unité de Mathématiques Appliquées (UMA) of ENSTA. We thank ENSTA and UMA for making these computing
resources available.
