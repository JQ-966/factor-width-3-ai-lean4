#!/usr/bin/env python3
"""
Exact zero-floating-point verification suite for:
  "Factor-Width-3 Rank of the Cube, Weighted Circular Ladders, and K_{2,3}-Free Bipartite Graphs"
  (Settling Both Conjectures in Section 6, Example 2 of Shaked-Monderer,
   Linear Algebra Appl. 752 (2027), 308-331)

Uses ONLY the Python standard library (fractions.Fraction, exact quadratic fields Q(sqrt(D)),
and integer nanosecond timing via time.perf_counter_ns). Zero floating-point arithmetic is
used anywhere in this script. All checks use explicit runtime exceptions (require()) rather
than assert statements, so verification remains enforced even under `python3 -O`.

Verifies:
  1. Exact weighted rank-1 width-3 decomposition A = sum_{j=1}^8 w_j z_j z_j^T
     with w_j in Q(sqrt(3))_{>0} and z_j in Q(sqrt(3))^8 (yielding real columns
     v_j = sqrt(w_j) z_j in R^8, noting sqrt(w_j) is not in Q(sqrt(3)) since
     N(w_j) = 2/3 is not a rational square) for both L(Q_3) and W W^T,
     confirming frank_3(W W^T) <= 8 (and hence = 8 < 10 by Corollary 1.2).
  2. Exact weighted rank-1 decompositions in Q(sqrt(D)) (with perfect-square
     radicands collapsed to Q via math.isqrt) for 50 three-parameter weighted
     circular ladders L_{alpha,beta,gamma}(C_m x K_2) (m = 3..12) and 16
     strictly positive definite shifted ladders L(C_{2r} x K_2) + delta * I_{4r}
     (r = 2, 3, delta > 0, parameterized by rational d > sqrt(3) on the larger
     root branch t = d^2 > 3 of Theorem 1.4).
  3. Pure-Fraction endpoint and bisection checks of the 1D Mobius map F on 60
     arbitrary positive rational edge-weight assignments on C_{2r} x K_2
     (r = 2, 3, 4), bracketing b* to interval width 2^{-100} (< 10^{-30}) and
     confirming exact Fraction Gram residual < 10^{-25} (full-interval
     containment and existence of b* are proved analytically in Theorem 1.3(a)
     and formalized in Lean 4).
  4. Exact integer sharpness witnesses for the K_{2,3}-free hypothesis of
     Theorem 1.1: (q+2) x q integer width-3 factors V_q with G(V_q V_q^T) = K_{2,q}
     for odd q in {3, 5, 7, 9, 11}, verifying frank_3(V_q V_q^T) <= q < q + 1
     (with equality = q by the bipartite edge-covering bound).
"""

from __future__ import annotations
from fractions import Fraction
import math
import random
import time
from typing import Dict, List, Tuple


def require(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise AssertionError(msg)


def require_width3_nonzero(vec: Dict[int, object], zero: object, label: str) -> None:
    """Verify exact support size 3 with all stored entries explicitly nonzero."""
    require(len(vec) == 3, f"{label}: expected 3 support entries, got {len(vec)}")
    for idx, val in vec.items():
        require(val != zero, f"{label}: zero entry stored at index {idx}")


# ---------------------------------------------------------------------------
# Exact Quadratic Field Arithmetic: Q(sqrt(D)) = { a + b*sqrt(D) : a, b in Q }
# Perfect-square radicands D = r^2 are collapsed to Q (D = 1) so no zero divisors exist.
# ---------------------------------------------------------------------------

class QSqrt:
    """Exact element a + b*sqrt(D) with a, b in Q and positive integer D (normalized if D is a square)."""
    __slots__ = ("a", "b", "D")

    def __init__(self, a, b=0, D: int = 3):
        require(D >= 1, f"Radicand D must be >= 1, got {D}")
        fa = a if isinstance(a, Fraction) else Fraction(a)
        fb = b if isinstance(b, Fraction) else Fraction(b)
        r = math.isqrt(D)
        if r * r == D:
            self.a = fa + fb * r
            self.b = Fraction(0)
            self.D = 1
        else:
            self.a = fa
            self.b = fb
            self.D = 1 if fb == 0 else D

    def _pair(self, other) -> Tuple["QSqrt", "QSqrt", int]:
        if isinstance(other, (int, Fraction)):
            o = QSqrt(other, 0, 1)
        elif isinstance(other, QSqrt):
            o = other
        else:
            raise TypeError(f"Unsupported operand type: {type(other)}")
        if self.D == o.D:
            return self, o, self.D
        if self.D == 1:
            return self, o, o.D
        if o.D == 1:
            return self, o, self.D
        raise AssertionError(f"Field mismatch: sqrt({self.D}) vs sqrt({o.D})")

    def __eq__(self, other: object) -> bool:
        if isinstance(other, QSqrt):
            if self.b == 0 and other.b == 0:
                return self.a == other.a
            return self.D == other.D and self.a == other.a and self.b == other.b
        if isinstance(other, (int, Fraction)):
            return self.a == other and self.b == 0
        return NotImplemented

    def __neg__(self) -> "QSqrt":
        return QSqrt(-self.a, -self.b, self.D)

    def __add__(self, other) -> "QSqrt":
        x, y, D = self._pair(other)
        return QSqrt(x.a + y.a, x.b + y.b, D)

    def __radd__(self, other) -> "QSqrt":
        return self.__add__(other)

    def __sub__(self, other) -> "QSqrt":
        x, y, D = self._pair(other)
        return QSqrt(x.a - y.a, x.b - y.b, D)

    def __rsub__(self, other) -> "QSqrt":
        x, y, D = self._pair(other)
        return QSqrt(y.a - x.a, y.b - x.b, D)

    def __mul__(self, other) -> "QSqrt":
        x, y, D = self._pair(other)
        return QSqrt(
            x.a * y.a + x.b * y.b * D,
            x.a * y.b + x.b * y.a,
            D,
        )

    def __rmul__(self, other) -> "QSqrt":
        return self.__mul__(other)

    def __truediv__(self, other) -> "QSqrt":
        x, y, D = self._pair(other)
        if y.b == 0:
            require(y.a != 0, "Division by zero in QSqrt")
            return QSqrt(x.a / y.a, x.b / y.a, D)
        denom = y.a * y.a - y.b * y.b * D
        require(denom != 0, "Division by zero in Q(sqrt(D))")
        return QSqrt(
            (x.a * y.a - x.b * y.b * D) / denom,
            (x.b * y.a - x.a * y.b) / denom,
            D,
        )

    def is_strictly_positive(self) -> bool:
        """Exact sign check for a + b*sqrt(D) > 0 with D > 0 (zero floating point)."""
        a, b, D = self.a, self.b, self.D
        if a >= 0 and b >= 0:
            return a > 0 or b > 0
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > b * b * D
        # a < 0 and b > 0
        return b * b * D > a * a

    def __repr__(self) -> str:
        return f"({self.a} + {self.b}*sqrt({self.D}))"


# ---------------------------------------------------------------------------
# 1. Exact Cube Q_3 Certificate in Q(sqrt(3)): L(Q_3) and W W^T
# ---------------------------------------------------------------------------

def verify_cube_exact_qsqrt3() -> None:
    D = 3
    a = QSqrt(Fraction(1, 2), Fraction(1, 2), D)   # (1 + sqrt(3))/2
    b = QSqrt(Fraction(1, 2), Fraction(-1, 2), D)  # (1 - sqrt(3))/2
    one = QSqrt(1, 0, D)
    zero = QSqrt(0, 0, D)

    # Verify fundamental algebraic identities
    require(a + b == one, "a + b != 1")
    require(a * b == QSqrt(Fraction(-1, 2), 0, D), "a*b != -1/2")
    require((one + a).is_strictly_positive(), "1 + a not > 0")
    require((one + b).is_strictly_positive(), "1 + b not > 0")
    require(a / (one + a) + b / (one + b) == zero, "Face diagonal cancellation failed")

    # Build 8 weighted rank-1 width-3 summands for L(Q_3)
    # Vertices: u_0..u_3 = 0..3, v_0..v_3 = 4..7
    # Bipartition of Q_3 = C_4 x K_2: parity(u_i) = i % 2, parity(v_i) = (i + 1) % 2
    def bip_sign(v: int) -> int:
        if v < 4:
            return 1 if (v % 2 == 0) else -1
        return 1 if ((v - 4) % 2 == 1) else -1

    terms: List[Tuple[QSqrt, Dict[int, QSqrt]]] = []
    for i in range(4):
        ui, ui1 = i, (i + 1) % 4
        vi, vi1 = 4 + i, 4 + (i + 1) % 4
        # Q(u_i, u_{i+1}, v_i; a) = (1/(1+a)) * ((1+a) e_{u_i} - e_{u_{i+1}} - a e_{v_i}) (..)^T
        terms.append((one / (one + a), {ui: one + a, ui1: -one, vi: -a}))
        # Q(v_{i+1}, v_i, u_{i+1}; b)
        terms.append((one / (one + b), {vi1: one + b, vi: -one, ui1: -b}))

    require(len(terms) == 8, "Expected 8 terms")
    for idx_t, (w, vec) in enumerate(terms):
        require(w.is_strictly_positive(), "Nonpositive weight")
        require_width3_nonzero(vec, zero, f"cube_term_{idx_t}")

    # Assemble exact 8x8 Gram matrix G in Q(sqrt(3))
    G = [[zero for _ in range(8)] for _ in range(8)]
    for w, vec in terms:
        for r, vr in vec.items():
            for c, vc in vec.items():
                G[r][c] = G[r][c] + w * vr * vc

    # Assemble exact Laplacian L(Q_3) and unsigned incidence Gram W W^T
    edges = []
    for i in range(4):
        edges.append((i, (i + 1) % 4))
        edges.append((4 + i, 4 + (i + 1) % 4))
        edges.append((i, 4 + i))
    require(len(edges) == 12, "Q_3 must have 12 edges")

    L = [[zero for _ in range(8)] for _ in range(8)]
    WWT = [[zero for _ in range(8)] for _ in range(8)]
    for p, q in edges:
        require(bip_sign(p) * bip_sign(q) == -1, f"Edge {(p,q)} violates bipartition")
        L[p][p] = L[p][p] + one
        L[q][q] = L[q][q] + one
        L[p][q] = L[p][q] - one
        L[q][p] = L[q][p] - one
        WWT[p][p] = WWT[p][p] + one
        WWT[q][q] = WWT[q][q] + one
        WWT[p][q] = WWT[p][q] + one
        WWT[q][p] = WWT[q][p] + one

    for r in range(8):
        for c in range(8):
            require(G[r][c] == L[r][c], f"G != L(Q_3) at ({r},{c}): {G[r][c]} vs {L[r][c]}")

    # Diagonal sign-switching yields an exact 8-column width-3 factorization of W W^T
    G_wwt = [[zero for _ in range(8)] for _ in range(8)]
    for w, vec in terms:
        svec = {idx: (val if bip_sign(idx) == 1 else -val) for idx, val in vec.items()}
        for r, vr in svec.items():
            for c, vc in svec.items():
                G_wwt[r][c] = G_wwt[r][c] + w * vr * vc

    for r in range(8):
        for c in range(8):
            require(G_wwt[r][c] == WWT[r][c], f"G_wwt != W W^T at ({r},{c})")


# ---------------------------------------------------------------------------
# 2. Exact Three-Parameter Weighted Ladders & Strictly Positive Definite Shifts
# ---------------------------------------------------------------------------

def verify_weighted_ladders_exact() -> int:
    """
    Verify exact 2m-column width-3 factorization in Q(sqrt(D)) for
    L_{alpha,beta,gamma}(C_m x K_2) for m = 3..12 and diverse exact weights.
    """
    # Self-test: perfect-square radicand collapses cleanly into Q (no zero divisors)
    require(QSqrt(0, 1, 49) == 7, "Square-radicand collapse failed for sqrt(49)")
    require(QSqrt(7, 1, 49) / QSqrt(2, 0, 1) == 7, "Arithmetic after square collapse failed")

    cases_checked = 0
    weight_triples = [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(2), Fraction(3), Fraction(5)),
        (Fraction(1), Fraction(7), Fraction(2)),
        (Fraction(5, 2), Fraction(3, 4), Fraction(11, 3)),
        (Fraction(1, 5), Fraction(9), Fraction(4)),
    ]
    for m in range(3, 13):
        n = 2 * m
        for alpha, beta, gamma in weight_triples:
            # u + v = gamma, u*v = -alpha*beta*gamma/(alpha+beta)
            # Discriminant = gamma^2 + 4*alpha*beta*gamma/(alpha+beta) = num/den
            disc_frac = gamma * gamma + Fraction(4) * alpha * beta * gamma / (alpha + beta)
            # Represent sqrt(disc_frac) = (1/den) * sqrt(num * den) in Q(sqrt(D))
            D = disc_frac.numerator * disc_frac.denominator
            scale = Fraction(1, disc_frac.denominator)
            zero = QSqrt(0, 0, D)
            one = QSqrt(1, 0, D)
            al = QSqrt(alpha, 0, D)
            be = QSqrt(beta, 0, D)
            ga = QSqrt(gamma, 0, D)
            sqrt_disc = QSqrt(0, scale, D)
            require(sqrt_disc * sqrt_disc == QSqrt(disc_frac, 0, D), "sqrt_disc check failed")

            u = (ga + sqrt_disc) / QSqrt(2, 0, D)
            v = (ga - sqrt_disc) / QSqrt(2, 0, D)
            a = u / al
            b = v / be
            require((one + a).is_strictly_positive(), f"1+a <= 0 for {(alpha,beta,gamma)}")
            require((one + b).is_strictly_positive(), f"1+b <= 0 for {(alpha,beta,gamma)}")

            G = [[zero for _ in range(n)] for _ in range(n)]
            L = [[zero for _ in range(n)] for _ in range(n)]
            for i in range(m):
                ui, ui1 = i, (i + 1) % m
                vi, vi1 = m + i, m + (i + 1) % m
                for (p, q, w) in [(ui, ui1, al), (vi, vi1, be), (ui, vi, ga)]:
                    L[p][p] = L[p][p] + w
                    L[q][q] = L[q][q] + w
                    L[p][q] = L[p][q] - w
                    L[q][p] = L[q][p] - w
                for (x, y, z, t, w) in [(ui, ui1, vi, a, al), (vi1, vi, ui1, b, be)]:
                    vec = {x: one + t, y: -one, z: -t}
                    wt = w / (one + t)
                    require(wt.is_strictly_positive(), "Nonpositive weight in ladder")
                    require_width3_nonzero(vec, zero, f"ladder_m{m}_i{i}")
                    for r, vr in vec.items():
                        for c, vc in vec.items():
                            G[r][c] = G[r][c] + wt * vr * vc
            for r in range(n):
                for c in range(n):
                    require(G[r][c] == L[r][c], f"Mismatch at m={m}, {(alpha,beta,gamma)}, ({r},{c})")
            cases_checked += 1
    return cases_checked


def verify_pd_shifted_ladders_exact() -> int:
    """
    Verify exact weighted rank-1 4r-column width-3 decompositions in Q(sqrt(D)) for strictly
    positive definite shifted ladders A_delta = L(C_{2r} x K_2) + delta * I_{4r} (delta > 0).
    For rational d > sqrt(3) (d^2 > 3, matching the manuscript's larger root branch t = d^2 > 3),
    set s^2 = d^2(d^2+3)/(d^2-1), which satisfies s^2 - 9 = (d^2 - 3)^2/(d^2 - 1) > 0, so
    delta = s - 3 > 0 and c_u = (s+d)/2 > c_v = (s-d)/2 > 0 lie in Q(sqrt(D)).
    """
    d_values = [
        Fraction(2, 1), Fraction(9, 4), Fraction(5, 2), Fraction(3, 1),
        Fraction(7, 2), Fraction(4, 1), Fraction(5, 1), Fraction(10, 1),
    ]
    checked = 0
    for d_frac in d_values:
        d2 = d_frac * d_frac
        require(d2 > 3, "d^2 must exceed 3 to match the larger root branch t > 3")
        s2_frac = d2 * (d2 + 3) / (d2 - 1)
        D = s2_frac.numerator * s2_frac.denominator
        sc = Fraction(1, s2_frac.denominator)
        zero = QSqrt(0, 0, D)
        one = QSqrt(1, 0, D)
        two = QSqrt(2, 0, D)
        three = QSqrt(3, 0, D)
        d_q = QSqrt(d_frac, 0, D)
        s_q = QSqrt(0, sc, D)
        require(s_q * s_q == QSqrt(s2_frac, 0, D), "s^2 check failed")
        delta_q = s_q - three
        require(delta_q.is_strictly_positive(), f"delta not > 0 at d={d_frac}")

        cu = (s_q + d_q) / two
        cv = (s_q - d_q) / two
        require(cu.is_strictly_positive() and cv.is_strictly_positive(), "c_u, c_v not > 0")
        require((cu - cv) == d_q, "c_u - c_v != d")

        a = cu / d_q
        b = -cv / d_q
        require(a + b == one, "a + b != 1")
        require(a / cu + b / cv == zero, "Face diagonal != 0")

        # Verify on C_{2r} x K_2 for r = 2 (Q_3) and r = 3 (C_6 x K_2)
        for m in (4, 6):
            n = 2 * m
            G = [[zero for _ in range(n)] for _ in range(n)]
            A = [[zero for _ in range(n)] for _ in range(n)]
            for i in range(n):
                A[i][i] = delta_q
            for i in range(m):
                ui, ui1 = i, (i + 1) % m
                vi, vi1 = m + i, m + (i + 1) % m
                for (x, y) in [(ui, ui1), (vi, vi1), (ui, vi)]:
                    A[x][x] = A[x][x] + one
                    A[y][y] = A[y][y] + one
                    A[x][y] = A[x][y] - one
                    A[y][x] = A[y][x] - one
                for (x, y, z, t, c_) in [(ui, ui1, vi, a, cu), (vi1, vi, ui1, b, cv)]:
                    vec = {x: c_, y: -one, z: -t}
                    wt = one / c_
                    require(wt.is_strictly_positive(), "Nonpositive weight")
                    require_width3_nonzero(vec, zero, f"pd_shift_d{d_frac}_m{m}_i{i}")
                    for r_i, vr in vec.items():
                        for c_i, vc in vec.items():
                            G[r_i][c_i] = G[r_i][c_i] + wt * vr * vc
            for r_i in range(n):
                for c_i in range(n):
                    require(G[r_i][c_i] == A[r_i][c_i], f"PD shift mismatch d={d_frac}, m={m}")
            checked += 1
    return checked


# ---------------------------------------------------------------------------
# 3. Exact Rational Interval Bracketing of 1D Mobius Fixed Point (Arbitrary Weights)
# ---------------------------------------------------------------------------

def verify_arbitrary_weight_mobius() -> int:
    """
    For 60 arbitrary positive rational edge-weight assignments on C_{2r} x K_2 (r = 2, 3, 4),
    perform finite PURE Fraction checks (universal interval containment F([-1, 0]) subset (-1, 0)
    is proved analytically in Theorem 1.3(a) and formalized in Lean CircularLadders.lean):
      - verify strict endpoint containment F(-1) in (-1, 0) and F(0) in (-1, 0), so g(-1) > 0, g(0) < 0;
      - run 100-step exact rational bisection bracketing b* in (-1, 0) to width 2^{-100} (< 10^{-30}),
        and check that the reconstructed 4r-column width-3 Gram matrix matches L_w to < 10^{-25} in exact Fraction!
    """
    rng = random.Random(20261213)
    tested = 0
    tol_bracket = Fraction(1, 10**30)
    tol_gram = Fraction(1, 10**25)

    for m in (4, 6, 8):
        for _ in range(20):
            al = [Fraction(rng.randint(1, 15), rng.randint(1, 5)) for _ in range(m)]
            be = [Fraction(rng.randint(1, 15), rng.randint(1, 5)) for _ in range(m)]
            ga = [Fraction(rng.randint(1, 15), rng.randint(1, 5)) for _ in range(m)]

            def F(b0: Fraction) -> Fraction:
                b = b0
                for i in range(m):
                    a = (ga[i] - be[(i - 1) % m] * b) / al[i]
                    require(a > 0, "a_i must be strictly positive")
                    x = al[i] * a / (1 + a)
                    require(x > 0, "x_i must be strictly positive")
                    b = -x / (be[i] + x)
                    require(Fraction(-1) < b < Fraction(0), "T_i left (-1, 0)")
                return b

            f_neg1 = F(Fraction(-1))
            f_zero = F(Fraction(0))
            require(f_neg1 > Fraction(-1) and f_neg1 < Fraction(0), "F(-1) not in (-1, 0)")
            require(f_zero > Fraction(-1) and f_zero < Fraction(0), "F(0) not in (-1, 0)")

            lo, hi = Fraction(-1), Fraction(0)
            # g(lo) = F(lo) - lo > 0, g(hi) = F(hi) - hi < 0
            while hi - lo > tol_bracket:
                mid = (lo + hi) / 2
                if F(mid) - mid > 0:
                    lo = mid
                else:
                    hi = mid
            b_star = (lo + hi) / 2

            # Reconstruct exact Gram matrix at b_star and compare with L_w
            a_list: List[Fraction] = []
            b_list: List[Fraction] = []
            b = b_star
            for i in range(m):
                a_i = (ga[i] - be[(i - 1) % m] * b) / al[i]
                x_i = al[i] * a_i / (1 + a_i)
                b_i = -x_i / (be[i] + x_i)
                a_list.append(a_i)
                b_list.append(b_i)
                b = b_i

            n = 2 * m
            G = [[Fraction(0) for _ in range(n)] for _ in range(n)]
            L = [[Fraction(0) for _ in range(n)] for _ in range(n)]
            for i in range(m):
                ui, ui1 = i, (i + 1) % m
                vi, vi1 = m + i, m + (i + 1) % m
                for (p, q, w) in [(ui, ui1, al[i]), (vi, vi1, be[i]), (ui, vi, ga[i])]:
                    L[p][p] += w; L[q][q] += w; L[p][q] -= w; L[q][p] -= w
                for (x_, y_, z_, t_, w_) in [
                    (ui, ui1, vi, a_list[i], al[i]),
                    (vi1, vi, ui1, b_list[i], be[i]),
                ]:
                    vec = {x_: 1 + t_, y_: Fraction(-1), z_: -t_}
                    require(1 + t_ > 0, "1 + t_ must be strictly positive")
                    wt = w_ / (1 + t_)
                    require(wt > 0, "Nonpositive weight")
                    require_width3_nonzero(vec, Fraction(0), f"mobius_m{m}_i{i}")
                    for r_i, vr in vec.items():
                        for c_i, vc in vec.items():
                            G[r_i][c_i] += wt * vr * vc
            for r_i in range(n):
                for c_i in range(n):
                    require(abs(G[r_i][c_i] - L[r_i][c_i]) < tol_gram, "Exact Mobius Gram mismatch")
            tested += 1
    return tested


# ---------------------------------------------------------------------------
# 4. Exact Sharpness Witness for K_{2,3}-Free Hypothesis (K_{2,q}, odd q >= 3)
# ---------------------------------------------------------------------------

def verify_k23_sharpness() -> int:
    """
    For every odd q in {3, 5, 7, 9, 11}, construct a (2+q) x q integer width-3 factor V
    with A = V V^T having exact matrix graph G(A) = K_{2,q}, proving
      frank_3(A) = q < q + 1 = ceil(|E(K_{2,q})|/2 + o(K_{2,q})/4).
    """
    checked = 0
    for q in (3, 5, 7, 9, 11):
        n = 2 + q
        # Columns j = 0..q-2: e_0 + e_1 + e_{2+j}
        # Column  j = q-1:    e_0 - (q-1) e_1 + e_{2+q-1}
        cols: List[Dict[int, int]] = []
        for j in range(q - 1):
            cols.append({0: 1, 1: 1, 2 + j: 1})
        cols.append({0: 1, 1: -(q - 1), 2 + (q - 1): 1})
        for col in cols:
            require_width3_nonzero(col, 0, f"k2q_q{q}")

        A = [[0] * n for _ in range(n)]
        for col in cols:
            for r, vr in col.items():
                for c, vc in col.items():
                    A[r][c] += vr * vc

        # Check exact matrix graph G(A) == K_{2, q}
        require(A[0][1] == 0 and A[1][0] == 0, f"A[0][1] != 0 for K_{{2,{q}}}")
        for i in range(2, n):
            require(A[0][i] != 0 and A[1][i] != 0, f"Missing edge of K_{{2,{q}}}")
            for j in range(i + 1, n):
                require(A[i][j] == 0, f"Spurious edge ({i},{j}) in K_{{2,{q}}}")

        # Verify parity formula without K_{2,3}-freeness would exceed q:
        edges = 2 * q
        odd_verts = 2  # vertices 0, 1 have odd degree q; vertices 2..n-1 have degree 2
        # ceil(edges/2 + odd_verts/4) = ceil(q + 1/2) = q + 1 > q
        require(4 * q < 2 * edges + odd_verts, "Expected strict violation of K_{2,3}-free bound")
        checked += 1
    return checked


def main() -> None:
    t0_ns = time.perf_counter_ns()

    print("[1/4] Verifying exact Q(sqrt(3)) weighted rank-1 cube Q_3 decompositions (L(Q_3) & W W^T)...")
    verify_cube_exact_qsqrt3()
    print("      PASS: Both L(Q_3) and W W^T verified identically as 8 positive-weighted Q(sqrt(3)) width-3 rank-1 sums!")

    print("[2/4] Verifying exact Q(sqrt(D)) weighted rank-1 sums for 3-parameter ladders & PD-shifted ladders...")
    n_w = verify_weighted_ladders_exact()
    n_pd = verify_pd_shifted_ladders_exact()
    require(n_w == 50, f"Expected 50 weighted ladders, got {n_w}")
    require(n_pd == 16, f"Expected 16 PD-shifted ladders, got {n_pd}")
    print(f"      PASS: {n_w}/50 weighted circular ladders (m=3..12) + {n_pd}/16 PD-shifted ladders (t = d^2 > 3) exact!")

    print("[3/4] Verifying pure-Fraction Mobius endpoint & bisection checks on arbitrary weighted ladders...")
    n_mob = verify_arbitrary_weight_mobius()
    require(n_mob == 60, f"Expected 60 arbitrary-weight ladders, got {n_mob}")
    print(f"      PASS: {n_mob}/60 arbitrary positive-weight ladders: bracket width 2^-100 (< 10^-30), exact Fraction Gram residual < 10^-25!")

    print("[4/4] Verifying exact integer sharpness witnesses for K_{2,q} (q = 3,5,7,9,11)...")
    n_k2q = verify_k23_sharpness()
    require(n_k2q == 5, f"Expected 5 K_{{2,q}} witnesses, got {n_k2q}")
    print(f"      PASS: {n_k2q}/5 K_{{2,q}} witnesses verified (frank_3 <= q < q + 1, exact = q by edge covering)!")

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print(f"\nALL EXACT VERIFICATIONS PASSED in {elapsed_ms // 1000}.{elapsed_ms % 1000:03d}s (zero floating point).")


if __name__ == "__main__":
    main()
