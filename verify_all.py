#!/usr/bin/env python3
"""
Independent portable stdlib-only verification script for FORM-20510:
Problem 4 (Bob Hearn's Subset Sums Problem) from
Demaine, Fleischer, Fraenkel, Nowakowski,
"Appendix B: Open problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory",
Theoretical Computer Science 313(3), 2004, pp. 539-543.

Tests:
  1. Exact rational arithmetic (fractions.Fraction):
     - Tricky halving-chain sets containing M/2, M/4, M/8, ...
     - 300 random finite positive sets S of size n = 1..6.
  2. Exact irrational arithmetic in Q(sqrt(2), sqrt(3)) using pure Python stdlib:
     - Elements a + b*sqrt(2) + c*sqrt(3) + d*sqrt(6) with exact sign decision.
     - Multiple linearly independent irrational positive sets S.
  3. Static audit of HearnSubsetSums.lean (no sorry, admit, axiom, native_decide, #eval, imports).
"""

from fractions import Fraction
import math
import os
import random
import re


# ---------------------------------------------------------------------------
# Exact arithmetic in the ordered field Q(sqrt(2), sqrt(3)) (pure stdlib)
# ---------------------------------------------------------------------------

def _sign_a_plus_b_sqrt2(a: Fraction, b: Fraction) -> int:
    """Exact sign of a + b*sqrt(2) in {-1, 0, 1}."""
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    # Opposite signs: compare a^2 vs 2*b^2
    diff = a * a - 2 * b * b
    if a > 0:
        return 1 if diff > 0 else -1
    else:
        return -1 if diff > 0 else 1


class QSqrt2Sqrt3:
    """Exact element a + b*sqrt(2) + c*sqrt(3) + d*sqrt(6) in Q(sqrt(2), sqrt(3))."""
    __slots__ = ("a", "b", "c", "d")

    def __init__(self, a=0, b=0, c=0, d=0):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            other = QSqrt2Sqrt3(other)
        return QSqrt2Sqrt3(self.a + other.a, self.b + other.b, self.c + other.c, self.d + other.d)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return QSqrt2Sqrt3(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            other = QSqrt2Sqrt3(other)
        return QSqrt2Sqrt3(self.a - other.a, self.b - other.b, self.c - other.c, self.d - other.d)

    def __truediv__(self, k):
        k = Fraction(k)
        return QSqrt2Sqrt3(self.a / k, self.b / k, self.c / k, self.d / k)

    def sign(self) -> int:
        """Exact sign of (a + b*sqrt(2)) + (c + d*sqrt(2))*sqrt(3) in {-1, 0, 1}."""
        sx = _sign_a_plus_b_sqrt2(self.a, self.b)
        sy = _sign_a_plus_b_sqrt2(self.c, self.d)
        if sx == 0 and sy == 0:
            return 0
        if sx >= 0 and sy >= 0:
            return 1
        if sx <= 0 and sy <= 0:
            return -1
        # Opposite signs: compare x^2 vs 3*y^2 in Q(sqrt(2))
        # x^2 = (a^2 + 2b^2) + (2ab)*sqrt(2)
        # 3y^2 = 3(c^2 + 2d^2) + 6(cd)*sqrt(2)
        da = (self.a * self.a + 2 * self.b * self.b) - 3 * (self.c * self.c + 2 * self.d * self.d)
        db = 2 * self.a * self.b - 6 * self.c * self.d
        sd = _sign_a_plus_b_sqrt2(da, db)
        return sd if sx > 0 else -sd

    def __eq__(self, other):
        if isinstance(other, (int, Fraction)):
            other = QSqrt2Sqrt3(other)
        return (self.a, self.b, self.c, self.d) == (other.a, other.b, other.c, other.d)

    def __hash__(self):
        return hash((self.a, self.b, self.c, self.d))

    def __lt__(self, other):
        if isinstance(other, (int, Fraction)):
            other = QSqrt2Sqrt3(other)
        return (self - other).sign() < 0

    def __le__(self, other):
        if isinstance(other, (int, Fraction)):
            other = QSqrt2Sqrt3(other)
        return (self - other).sign() <= 0

    def __gt__(self, other):
        if isinstance(other, (int, Fraction)):
            other = QSqrt2Sqrt3(other)
        return (self - other).sign() > 0

    def __ge__(self, other):
        if isinstance(other, (int, Fraction)):
            other = QSqrt2Sqrt3(other)
        return (self - other).sign() >= 0

    def __repr__(self):
        return f"({self.a}+{self.b}√2+{self.c}√3+{self.d}√6)"


# ---------------------------------------------------------------------------
# Constructive algorithm matching HearnSubsetSums.lean
# ---------------------------------------------------------------------------

def subset_sums(S, zero):
    sums = {zero}
    for s in S:
        sums = sums | {x + s for x in sums}
    return sorted(sums)


def halving_depth(X):
    M = X[-1]
    Xset = set(X)
    k = 0
    cur = M / 2
    while cur in Xset:
        k += 1
        cur = cur / 2
    return k


def construct_superincreasing(X, eps, zero):
    """
    Construct a sorted strictly superincreasing list T such that:
      - all t in T satisfy t > 0
      - t_i > sum_{j < i} t_j for all i
      - X is a subset of Sigma(T)
      - sum(T) < max(X) + eps
    """
    X = sorted(set(X))
    assert X[0] == zero
    if len(X) == 1:
        return []
    M = X[-1]
    if len(X) == 2:
        return [M]

    half = M / 2
    X_le = [x for x in X if x <= half]
    X_gt = [x for x in X if x > half]
    y = X_le[-1]
    z = X_gt[0]

    if y < half:
        # Case 1: M/2 not in X
        t = z if z <= M - y else (M - y)
        X_next = sorted(set(X_le) | {x - t for x in X_gt})
        assert len(X_next) < len(X)
        assert X_next[-1] == M - t
        gap = (t + t) - M
        eps_next = gap if gap <= eps else eps
        return construct_superincreasing(X_next, eps_next, zero) + [t]
    else:
        # Case 2: M/2 in X
        k = halving_depth(X)
        assert k >= 1
        target = M
        for _ in range(k + 1):
            target = target / 2
        assert target not in set(X)
        cands = [eps / 2, z - half]
        for x in X_gt:
            d = (x - half) - target
            if d > zero:
                cands.append(d)
        eta = min(cands)
        delta = eta / 2
        t = half + delta
        X_next = sorted(set(X_le) | {x - t for x in X_gt})
        assert len(X_next) <= len(X)
        assert X_next[-1] == half
        assert target not in set(X_next)
        assert halving_depth(X_next) < k
        return construct_superincreasing(X_next, delta, zero) + [t]


def verify_cover(X, T, eps, zero):
    # 1. Positivity & superincreasing
    running = zero
    for t in T:
        assert t > zero, f"Non-positive element: {t}"
        assert t > running, f"Not superincreasing: {t} <= {running}"
        running = running + t
    # 2. Sum bound
    assert running < X[-1] + eps, f"Sum bound violated: {running} >= {X[-1] + eps}"
    # 3. Every x in X is a subset sum of T (verified via greedy decomposition)
    for x in X:
        rem = x
        for t in reversed(T):
            if rem >= t:
                rem = rem - t
        assert rem == zero, f"Failed to represent {x}"


def run_tests():
    # --- Part 1: Tricky rational sets with halving chains ---
    tricky = [
        [Fraction(0), Fraction(1, 2), Fraction(1)],
        [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1)],
        [Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(3, 5), Fraction(1)],
        [Fraction(0), Fraction(1, 16), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(7, 10), Fraction(1)],
        subset_sums([Fraction(1), Fraction(1), Fraction(1)], Fraction(0)),
        subset_sums([Fraction(2), Fraction(3), Fraction(4), Fraction(5)], Fraction(0)),
    ]
    for idx, X in enumerate(tricky):
        eps = Fraction(1, 100)
        T = construct_superincreasing(X, eps, Fraction(0))
        verify_cover(X, T, eps, Fraction(0))
    print(f"[PASS] {len(tricky)} tricky halving-chain & rational cases verified.")

    # --- Part 2: 300 random positive rational sets S ---
    rng = random.Random(2026)
    for _ in range(300):
        n = rng.randint(1, 6)
        S = [Fraction(rng.randint(1, 500), rng.randint(1, 50)) for _ in range(n)]
        X = subset_sums(S, Fraction(0))
        eps = Fraction(1, 10)
        T = construct_superincreasing(X, eps, Fraction(0))
        verify_cover(X, T, eps, Fraction(0))
    print("[PASS] 300 random rational subset-sum instances (n = 1..6) verified.")

    # --- Part 3: Exact irrational instances in Q(sqrt(2), sqrt(3)) ---
    zero_irr = QSqrt2Sqrt3(0)
    one = QSqrt2Sqrt3(1)
    s2 = QSqrt2Sqrt3(0, 1, 0, 0)
    s3 = QSqrt2Sqrt3(0, 0, 1, 0)
    s6 = QSqrt2Sqrt3(0, 0, 0, 1)

    irr_sets = [
        [one, s2, one + s2],
        [one, s2, s3, one + s2],
        [one, s2, s3, s6],
        [one, one + s2 / 10, one + s3 / 10, one + s6 / 10],
        [s2 / 3, s3 / 4, s6 / 5, one, one + s2 / 7],
    ]
    for idx, S in enumerate(irr_sets):
        X = subset_sums(S, zero_irr)
        eps = QSqrt2Sqrt3(Fraction(1, 100))
        T = construct_superincreasing(X, eps, zero_irr)
        verify_cover(X, T, eps, zero_irr)
        print(f"  Irrational test {idx}: |S|={len(S)}, |Sigma(S)|={len(X)}, |T|={len(T)} OK")
    print(f"[PASS] {len(irr_sets)} exact irrational Q(sqrt(2), sqrt(3)) instances verified.")

    # --- Part 4: Static audit of HearnSubsetSums.lean ---
    lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "HearnSubsetSums.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        src = f.read()
    # Strip comments before checking forbidden tokens
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_comments = re.sub(r"--.*", "", no_block)
    for bad in ["sorry", "admit", "native_decide", "implemented_by", "#eval", "import "]:
        assert bad not in no_comments, f"Forbidden token '{bad}' found in HearnSubsetSums.lean!"
    assert not re.search(r"^\s*axiom\b", no_comments, flags=re.M), "Custom axiom found!"
    assert not re.search(r"^\s*(macro|macro_rules|elab)\b", no_comments, flags=re.M), "Macro/elab found!"
    print(f"[PASS] Static audit of HearnSubsetSums.lean ({len(src.splitlines())} lines) passed.")


if __name__ == "__main__":
    run_tests()
