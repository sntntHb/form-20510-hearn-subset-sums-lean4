[![Verify Lean 4](https://github.com/sntntHb/form-20510-hearn-subset-sums-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/form-20510-hearn-subset-sums-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25473675.svg)](https://doi.org/10.5281/zenodo.25473675)

# FORM-20510: Open Problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory

**Source paper:** Erik D. Demaine, Rudolf Fleischer, Aviezri S. Fraenkel, and Richard J. Nowakowski, *"Appendix B: Open problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory"*, *Theoretical Computer Science* **313**(3), 2004, pp. 539–543 (DOI `10.1016/j.tcs.2003.09.012`).

## Resolved Problem

**Problem 4 (Subset sums — Bob Hearn):**

> Given a set $S$ of $n$ positive real numbers is there a set $T$ of $m$ positive real numbers satisfying the following conditions?
> - **(a)** any subset sum of $S$ can be represented as a subset sum of $T$; and
> - **(b)** the numbers in $T$ grow exponentially, i.e., each member of $T$ is strictly larger than the sum of all the smaller numbers in $T$.

**Resolution:** **YES (completely proved and formalized in standalone Lean 4).**
We prove a strictly stronger constructive theorem: in any 2-divisible linearly ordered abelian group $G$ (and in particular for the concrete real numbers $\mathbb{R}$, constructed from scratch via Cauchy sequences of rationals), for every finite set $X \subset G_{\ge 0}$ with $0 \in X$ and every $\varepsilon > 0$, there exists a finite set $T = \{t_1 < \dots < t_m\} \subset G_{>0}$ of strictly positive, distinct, superincreasing elements ($t_i > \sum_{j < i} t_j$) such that $X \subseteq \Sigma(T)$ and $\sum_{i=1}^m t_i < \max(X) + \varepsilon$. Applying this to $X = \Sigma(S)$ resolves Problem 4 completely.

*(Note: Problem 3, Spencer's dyadic-box packing conjecture, was intentionally excluded per the zero-duplicate-PR rule.)*

## Files

- [`HearnSubsetSums.lean`](HearnSubsetSums.lean) — Pure standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only; 1,876 lines). Includes both the general theorem (`hearn_subset_sums_general`) and a complete from-scratch Cauchy-sequence construction of `Real` instantiating the verbatim real-number theorem (`hearn_subset_sums_real`).
- [`verify_all.py`](verify_all.py) — Portable Python 3 standard-library-only verification script testing the constructive algorithm on exact rationals, tricky halving chains, 300 random instances, and exact irrational sets in $\mathbb{Q}(\sqrt{2}, \sqrt{3})$, plus a static audit of `HearnSubsetSums.lean`.
- [`REPORT.md`](REPORT.md) — Complete catalogue of the 2002 Dagstuhl open problems (excluding Problem 3), literature audit through December 2026, full mathematical proof of Problem 4, and formalization summary.

## Verification

```powershell
# Lean 4 formal verification (zero errors, zero warnings, standard axioms only)
elan run leanprover/lean4:v4.36.0 lean HearnSubsetSums.lean

# Independent Python stdlib verification
python verify_all.py
```

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25473675`](https://doi.org/10.5281/zenodo.25473675)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25473674`](https://doi.org/10.5281/zenodo.25473674)
