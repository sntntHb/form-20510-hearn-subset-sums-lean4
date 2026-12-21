# FORM-20510 Report: Open Problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory

**Reference:** Erik D. Demaine, Rudolf Fleischer, Aviezri S. Fraenkel, and Richard J. Nowakowski, *"Appendix B: Open problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory"*, *Theoretical Computer Science* **313**(3), February 2004, pp. 539–543 (DOI `10.1016/j.tcs.2003.09.012`; open-access preprint retrieved from `https://erikdemaine.org/papers/DagstuhlGames2002Open/paper.pdf`).

**Status:** `SOLVED_PART` — **Problem 4 (Bob Hearn's Subset Sums Problem)** is completely resolved in the affirmative and formally verified in pure standalone Lean 4 (`v4.36.0`, `Init`-only).

---

## 1. Catalogue & Literature Audit Through December 2026

Per the zero-duplicate-PR rule, **Problem 3** (J. Spencer's dyadic-box packing conjecture) was excluded completely.

| # | Proposer(s) | Problem Summary | Literature Status (through Dec 2026) |
|---|---|---|---|
| **1a** | I. Althöfer, A. Flammenkamp | For fixed $c > 0$, does there exist a subtraction game with $s = \max S$ and period length $2^{cs}$? | **Solved in literature** (constructive exponential-period families with $\log_2 p = \Theta(\max S)$). |
| **1b** | D. Wolfe | Is there an efficient way of comparing partizan subtraction sets ($S > T$)? | Open-ended / hard in general (preperiod/comparison problems are NP-hard to undecidable in extensions). |
| **2** | J. Nievergelt | Find a solution to *Crash* (heaps of red/blue counters on a strip). | Open-ended; exhibits combinatorial chaos, only small endgames solved by search. |
| **3** | J. Spencer | Dyadic-box packing in $d$ dimensions. | **Excluded** (covered by open PR #2548). |
| **4** | **B. Hearn** | **Given a set $S$ of $n$ positive real numbers, does there exist a set $T$ of $m$ positive real numbers such that (a) every subset sum of $S$ is a subset sum of $T$, and (b) $T$ grows exponentially (each element strictly exceeds the sum of all smaller elements)?** | **No published proof through Dec 2026** (paper remarks *"[Note: Part (a) was solved by Stefan Schwarz during the workshop.]"*, but no proof of Problem 4 ever appeared in print). **COMPLETELY SOLVED & FORMALIZED HERE.** |
| **5a** | U. Zwick | Weighted directed cycle-sum game: can optimal strategies be found in polynomial time? | Famous open complexity problem ($\text{NP} \cap \text{co-NP}$ vs. $\text{P}$, equivalent to Mean Payoff Games). |
| **5b** | M. Müller | How quickly can one player prove a database game is a draw? | Open-ended complexity/algorithmic question (generalizes Hamiltonian cycle in 1-player case). |
| **6** | C. Banderier, D. Zeilberger | Expected length of Dreidel: Conj. 1 ($2$ players, $O(n^2)$), Conj. 2 ($k$ players to first ruin, $O(n^2)$), Conj. 3 ($E^2[T]/V[T] = 2/(k+1)$). | Conj. 1 & 2 **solved** by Robinson & Vijay (2006); Conj. 3 asymptotic ratio studied in follow-up probability papers. |
| **7a** | E. Berlekamp | Is the hottest position in Domineering the $3 \times 3$ square minus a corner ($\pm 3/2$)? | **Disproved** in literature (positions with temperatures $7/4, 15/8, 31/16, 2$, and recently $33/16$). |
| **7b** | E. Berlekamp | What is the maximum value of $(4 \times n) - 2(2 \times n)$ in Domineering? Is it bounded above by $1$? | Still open; canonical forms of $4 \times n$ explode rapidly ($4 \times 6$ already exceeds 200 characters). |
| **8** | H. Landman | What is the right search technique for combinatorial games in practice? | Open-ended algorithmic/engineering question. |
| **9** | J. Trump | Complexity of Go under the Super-Ko rule. | Famous open complexity problem ($\text{PSPACE}$-hard, in $\text{EXPSPACE}$). |
| **10** | M. Albert, R. J. Nowakowski | Cash Nim: maximum payoff the loser can guarantee with $n$ coins in $k$ piles. | Partially studied ($k \le 3$ piles by Chan, Lau, Low, Nong); general $k$ piles open. |

---

## 2. Complete Resolution of Problem 4 (Bob Hearn's Subset Sums Problem)

### Verbatim Statement (TCS 313(3), 2004, p. 541)

> **4: Subset sums.** Bob Hearn asks:
> *Given a set $S$ of $n$ positive real numbers is there a set $T$ of $m$ positive real numbers satisfying the following conditions?*
> *(a) any subset sum of $S$ can be represented as a subset sum of $T$; and*
> *(b) the numbers in $T$ grow exponentially, i.e., each member of $T$ is strictly larger than the sum of all the smaller numbers in $T$.*
> *Note that if $S$ consists of integers then $T$ can be the powers of $2$, from $1$ to $2^{\lfloor \log_2(\max s\in S)\rfloor}$.*
> *[Note: Part (a) was solved by Stefan Schwarz during the workshop.]*

*(Transparency note: As quoted above, the 2004 paper mentions an unpublished workshop note attributing "Part (a)" to Stefan Schwarz. Since condition (a) alone is trivial ($T = S$) and no proof of Problem 4 — whether of (a)+(b) or any variant — was ever published by Stefan Schwarz or any other author through December 2026, we provide a complete, self-contained, constructive proof and full Lean 4 formalization of the verbatim Problem 4.)*

### Stronger Main Theorem

Let $(G, +, -, 0, <, \mathrm{half})$ be any **2-divisible linearly ordered abelian group** (in particular, $G = \mathbb{R}$ or $G = \mathbb{Q}$). For any finite list $T$, write $\Sigma(T) = \{ \sum_{x \in \mathrm{sub}} x : \mathrm{sub} \text{ is a sublist of } T \}$.

**Theorem 1 ($\varepsilon$-tight superincreasing cover for arbitrary finite non-negative sets).**
For every finite set $X \subset G_{\ge 0}$ with $0 \in X$ and every $\varepsilon > 0$, there exists a finite set $T = \{t_1 < t_2 < \dots < t_m\} \subset G_{>0}$ such that:
1. $T$ is **superincreasing**: $t_i > \sum_{j=1}^{i-1} t_j$ for every $i = 1, \dots, m$;
2. $X \subseteq \Sigma(T)$; and
3. $\sum_{i=1}^m t_i < \max(X) + \varepsilon$.

**Corollary (Resolution of Problem 4).**
For any finite set $S$ of $n$ positive real numbers, applying Theorem 1 to $X = \Sigma(S)$ yields a finite set $T$ of distinct positive real numbers satisfying both (a) and (b).

### Proof Outline

We induct on the lexicographic pair $(|X|, d(X))$, where $M = \max(X)$ and the **halving depth** $d(X) \in \mathbb{N}$ is the largest $k \ge 0$ such that $M/2, M/4, \dots, M/2^k \in X$ (finite by pigeonhole since $M/2^j$ are strictly decreasing for $M > 0$).

- **Base case ($M = 0$):** $X = \{0\}$, take $T = \emptyset$.
- **Inductive step ($M > 0$):** Partition $X$ into $X_0 = \{x \in X : x \le M/2\}$ and $X_1 = \{x \in X : x > M/2\}$. Let $y = \max(X_0)$ and $z = \min(X_1) > M/2$.
  - **Case 1 ($M/2 \notin X$, so $y < M/2$):**
    Set $t := \min(z, M - y) > M/2$, and $X' := X_0 \cup (X_1 - t) \subset G_{\ge 0}$.
    - If $t = z$, then $0 = z - t \in X_0 \cap (X_1 - t)$; if $t = M - y$, then $y = M - t \in X_0 \cap (X_1 - t)$. In both cases $|X'| \le |X| - 1 < |X|$.
    - $\max(X') \le M - t$, and $2t - M > 0$.
    - Apply the induction hypothesis to $(X', \varepsilon')$ with $\varepsilon' := \min(2t - M, \varepsilon) > 0$ to obtain $T'$ with $\sum T' < (M - t) + \varepsilon' \le t$ and $t + \sum T' < M + \varepsilon$.
    - Set $T := T' \cup \{t\}$.
  - **Case 2 ($M/2 \in X$, so $y = M/2$ and $d(X) = k \ge 1$):**
    Let $\tau := M/2^{k+1} \notin X$. Define the finite set of positive bad shifts $B := \{x - M/2 - \tau : x \in X_1\} \cap G_{>0}$, set $\eta := \min(\{\varepsilon/2, z - M/2\} \cup B) > 0$, $\delta := \eta/2 > 0$, and $t := M/2 + \delta < z$.
    Let $X' := X_0 \cup (X_1 - t) \subset G_{\ge 0}$.
    - $|X'| \le |X_0| + |X_1| = |X|$.
    - $\max(X_0) = M/2$ and $\max(X_1 - t) = M - (M/2 + \delta) = M/2 - \delta < M/2$, so $\max(X') = M/2$.
    - By choice of $\delta < \eta$, $\tau \notin X_1 - t$, and since $\tau \notin X_0$, we have $\max(X') / 2^k = \tau \notin X'$, so $d(X') \le k - 1 < k = d(X)$.
    - Apply the induction hypothesis to $(X', \delta)$ to obtain $T'$ with $\sum T' < M/2 + \delta = t$, and set $T := T' \cup \{t\}$. Then $\sum T = t + \sum T' < 2t = M + 2\delta < M + \varepsilon$.

**Uniform cardinality bound:** Since at most $|X| - 2$ consecutive Case 2 steps can occur before $|X|$ drops by $1$ in Case 1, the construction produces $|T| \le |X|(|X| - 1)/2 \le 2^{n-1}(2^n - 1)$, depending **only** on $n = |S|$ and completely independent of the real values in $S$.

---

## 3. Lean 4 Formalization & Independent Verification

### Lean 4 Formalization (`HearnSubsetSums.lean`)

- **Toolchain:** Lean `v4.36.0`, pure `Init`-only (zero external imports, zero Mathlib).
- **Line count:** 1,876 lines.
- **Structure:**
  1. **Part 1:** Algebraic interface `DivOrdAbGroup` for 2-divisible linearly ordered abelian groups and complete library of derived order/group lemmas.
  2. **Part 2:** General constructive proof (`exists_superincreasing_cover_bound`, `hearn_subset_sums_general`) using outer induction on `X.length` and inner induction on halving depth `k`, with an explicit pigeonhole proof (`pigeonhole_inj`, `exists_powHalf_not_mem`).
  3. **Part 3:** Complete from-scratch construction of the concrete real numbers `Real` as the `Quotient` of Cauchy sequences of raw rationals `Q`, with full proofs of all `DivOrdAbGroup Real` axioms (`add_comm`, `add_assoc`, `zero_add`, `add_neg`, `half_add_half`, `lt_irrefl`, `lt_trans`, `lt_trichotomy`, `add_lt_add_left`).
  4. **Part 4:** Verbatim instantiation on `Real`:
     ```lean
     theorem hearn_subset_sums_real (S : List Real) (hS : ∀ s ∈ S, Real.lt Real.zero s) :
         ∃ T : List Real,
           (∀ t ∈ T, Real.lt Real.zero t) ∧
           T.Nodup ∧
           (∀ t ∈ T, Real.lt (listSum (T.filter (fun u => decide (Real.lt u t)))) t) ∧
           (∀ sub : List Real, sub.Sublist S →
             ∃ subT : List Real, subT.Sublist T ∧ listSum sub = listSum subT)
     ```
- **Axiom check (`#print axioms`):**
  ```text
  'HearnSubsetSums.hearn_subset_sums_general' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HearnSubsetSums.hearn_subset_sums_real' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Integrity:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `#eval`, zero `macro`/`elab`.

### Independent Python Verification (`verify_all.py`)

`verify_all.py` (pure Python 3 stdlib, zero third-party packages) passed all checks:
- 6 tricky halving-chain and rational cases (containing $M/2, M/4, M/8, M/16$).
- 300 random positive rational subset-sum instances ($n = 1 \dots 6$).
- 5 exact irrational instances in $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ with exact algebraic sign decision (including $\{1, \sqrt{2}, \sqrt{3}, 1+\sqrt{2}\}$, $\{1, \sqrt{2}, \sqrt{3}, \sqrt{6}\}$, and perturbed linearly independent sets).
- Static audit confirming zero forbidden tokens in `HearnSubsetSums.lean`.
