# Front-Localized DPLL with Linear Weight Heuristics and Two-Tier Lookahead

Reference C++17 implementation, verification suite, and LaTeX manuscript accompanying the preprint:

> **Linear Weight Heuristics and Two-Tier Front-Localized Lookahead in Tree-Like DPLL at the Random 3-SAT Threshold**
> **Author:** R. Golubin (Moscow region, Russia, `grominc@gmail.com`)
> **Date:** November 2026

---

## Repository Structure

* `formula.hpp` — CSR clause storage, bitset activity masks, $O(1)$ bucket priority queue, unit propagation, and satisfying-assignment model verifier (`verify_model`).
* `solver.hpp` — `BranchCounter` implementing front-localized branching over $N_{1,2}(v_{\mathrm{last}})$, balanced root hub selection ($m_2 = 0$), and two-tier Top-$K$ lookahead (global branch-free deduction for Failed Literals & Necessary Assignments + strictly localized branching).
* `stats.hpp` — Online computation of arithmetic mean $\bar{V}$, median $p_{50}(V)$, geometric mean $\mathbb{E}[\log_2 V] \pm \mathrm{SE}$, and complexity exponents $\gamma_{\mathrm{geom}}$ and $\gamma_{\mathrm{arith}}$.
* `main.cpp` — CLI driver, DIMACS CNF parser, invariants checker, and CSV exporter.
* `test_suite.cpp` — Automated verification suite (4,500 cross-checks against an exact $2^n$ brute-force oracle).
* `Makefile` — Build rules for `dpll` and `run_tests`.
* `main_en.tex` / `main_en.pdf` — Preprint manuscript.

---

## Build & Verification

Requires a C++17-compatible compiler (`g++` or `clang++`).

```bash
make
./run_tests
```

`./run_tests` generates 900 random 3-CNF instances across $n \in \{8, 12, 16\}$ and $\alpha \in \{3.5, 4.26, 5.0\}$ and verifies all 5 solver configurations ($K \in \{0, 2, 5, n\}$ and cofactor orthogonalization) against an exact $2^n$ brute-force oracle, checking bucket invariants, rollback cleanliness, and model validity.

---

## Reproducing Benchmarks

```bash
# Base front-localized mode (K = 0, w = 6.45 -> w_mult = 129)
./dpll <path_to_cnf_folder> --lookahead 0 --w 129

# Two-tier lookahead mode at frontier radius K ≈ sqrt(n) (e.g., K = 16 for n = 250)
./dpll <path_to_cnf_folder> --lookahead 16 --w 160

# Two-tier full probing mode (K = N, e.g., K = 100 / 125 / 250 / 400)
./dpll <path_to_cnf_folder> --lookahead 250 --w 160
```

### Key CLI Flags

* `--lookahead K` — Total probing budget $K$ per node (`0` disables lookahead; `K > 0` enables two-tier probing).
* `--w M` — Integer weight multiplier for $d_2(v)$ in $W(v) = M \cdot d_2(v) + 20 \cdot d_3(v)$ (defaults to `129` for `K=0` and `160` for `K>0`).
* `--single FILE` — Run on a single `.cnf` file.
* `--csv FILE` — Export per-instance metrics to CSV.

---

## Acknowledgments

Manuscript formatting, structural editing, and LaTeX preparation were assisted by Google Gemini.
