"""
Exact, zero-float, AST-audited verification suite for:
  "The Four-Chebyshev Sum-of-Squares Collapse of Haar Gauge Matching
   Polynomials Across Classical Compact Lie Groups"

Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
License: MIT

Every Weyl-Andreief-Cauchy-Binet determinant, Four-Chebyshev sum-of-squares
identity, Sturm real-root count, finite 5-design quadrature (Hurwitz 2T and
dihedral D_6), and non-unicyclic K_4 Haar integral is verified in exact
integer, rational, or symbolic SymPy arithmetic (ZERO floats, AST-enforced).
"""

from __future__ import annotations

import ast
import inspect
import itertools
import math
from pathlib import Path
from typing import Dict, List, Sequence

import sympy as sp
from sympy.polys.domains import ZZ_I
from sympy.polys.matrices import DomainMatrix


# ============================================================================
# AST ZERO-FLOAT SELF-AUDIT
# ============================================================================

def audit_zero_float_ast(filepath: Path | str | None = None) -> List[str]:
    """Return any floating-point literals, float()/complex() calls, or .evalf()/.N()
    calls in this source file. An empty list certifies zero floating-point usage."""
    target = Path(filepath) if filepath is not None else Path(inspect.getfile(audit_zero_float_ast))
    tree = ast.parse(target.read_text(encoding="utf-8"), filename=str(target))
    violations: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                violations.append(f"Line {node.lineno}: call to {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n", "N"}:
                violations.append(f"Line {node.lineno}: call to .{node.func.attr}()")
    return violations


# ============================================================================
# 1. WEYL-ANDREIEF-CAUCHY-BINET & FOUR-CHEBYSHEV IDENTITIES (THEOREM 2.1)
# ============================================================================

def verify_cycle_reduction(lengths: Sequence[int] = (3, 4, 5, 6, 7)) -> Dict[int, bool]:
    """Verify exact scalar magnetic cycle determinant:
    det(x I_L - A_{C_L(z)}) = 2*T_L(x/2) - (z + 1/z) for all L in lengths."""
    x, z = sp.symbols("x z")
    out: Dict[int, bool] = {}
    for L in lengths:
        M = sp.zeros(L, L)
        for i in range(L):
            M[i, i] = x
        for i in range(L - 1):
            M[i, i + 1] = -1
            M[i + 1, i] = -1
        M[0, L - 1] = -z
        M[L - 1, 0] = -1 / z
        det_val = sp.expand(M.det())
        expected = sp.expand(2 * sp.chebyshevt(L, x / 2) - (z + 1 / z))
        assert det_val == expected, f"Cycle reduction mismatch at L={L}: {det_val} vs {expected}"
        out[L] = True
    return out


def verify_weyl_andreief_and_four_chebyshev(max_m: int = 7) -> Dict[str, bool]:
    """Verify Theorem 2.1(a)-(f) in exact symbolic arithmetic:
    - U(d): Toeplitz Andreief determinant == U_d(y/2) for d = 1..2*max_m.
    - USp(2m) (Type C_m): Gram det(A^T A) == sum_{r=0}^m U_r(y/2)^2 == (U_{2m+2}(y/2) - (2m+3))/(y^2 - 4).
    - SO(2m) (Type D_m): Gram det(A^T A) == 2 + 4*sum_{r=1}^m T_r(y/2)^2 == U_{2m}(y/2) + (2m+1).
    - O(2m)^-: (y^2 - 4) * sum_{r=0}^{m-1} U_r(y/2)^2 == U_{2m}(y/2) - (2m+1).
    - SO(2m+1) (Type B_m): (y - 2) * Gram det(A^T A) == (y - 2) * sum_{r=0}^m W_r(y/2)^2 == U_{2m+1}(y/2) - (2m+2).
    - O(2m+1)^-: (y + 2) * sum_{r=0}^m V_r(y/2)^2 == U_{2m+1}(y/2) + (2m+2).
    - O(d) = (SO(d) + O(d)^-)/2 == U_d(y/2) for all d."""
    y = sp.Symbol("y")
    U = lambda r: sp.chebyshevu(r, y / 2)
    T = lambda r: sp.chebyshevt(r, y / 2)
    W = lambda r: U(r) + (U(r - 1) if r >= 1 else sp.Integer(0))
    V = lambda r: U(r) - (U(r - 1) if r >= 1 else sp.Integer(0))

    # U(d) Toeplitz Andreief determinant
    for d in range(1, 2 * max_m + 1):
        M_u = sp.Matrix(d, d, lambda i, j: y if i == j else (-1 if abs(i - j) == 1 else 0))
        assert sp.expand(M_u.det()) == sp.expand(U(d))

    for m in range(1, max_m + 1):
        # Type C_m: USp(2m)
        A_usp = sp.Matrix(m + 1, m, lambda r, c: y if r == c else (-1 if abs(r - c) == 1 else 0))
        det_usp = sp.expand((A_usp.T * A_usp).det())
        sos_usp = sp.expand(sum(U(r) ** 2 for r in range(m + 1)))
        assert det_usp == sos_usp
        assert sp.expand((y**2 - 4) * sos_usp) == sp.expand(U(2 * m + 2) - (2 * m + 3))

        # Type D_m: SO(2m) and O(2m)^-
        s2 = sp.sqrt(2)
        A_so_even = sp.zeros(m + 1, m)
        for c in range(m):
            A_so_even[c, c] = y
            if c == 0:
                A_so_even[1, 0] = -s2
            elif c == 1:
                A_so_even[0, 1] = -s2
                A_so_even[2, 1] = -1
            else:
                A_so_even[c - 1, c] = -1
                A_so_even[c + 1, c] = -1
        det_so_even = sp.expand((A_so_even.T * A_so_even).det())
        sos_so_even = sp.expand(2 + 4 * sum(T(r) ** 2 for r in range(1, m + 1)))
        target_so_even = sp.expand(U(2 * m) + (2 * m + 1))
        assert det_so_even == sos_so_even == target_so_even

        q_o_even_neg = sp.expand((y**2 - 4) * sum(U(r) ** 2 for r in range(m)))
        target_o_even_neg = sp.expand(U(2 * m) - (2 * m + 1))
        assert q_o_even_neg == target_o_even_neg
        assert sp.expand((det_so_even + q_o_even_neg) / 2) == sp.expand(U(2 * m))

        # Type B_m: SO(2m+1) and O(2m+1)^-
        A_so_odd = sp.Matrix(
            m + 1,
            m,
            lambda r, c: (
                y + 1 if (r == 0 and c == 0) else (y if r == c else (-1 if abs(r - c) == 1 else 0))
            ),
        )
        det_so_odd = sp.expand((y - 2) * (A_so_odd.T * A_so_odd).det())
        sos_so_odd = sp.expand((y - 2) * sum(W(r) ** 2 for r in range(m + 1)))
        target_so_odd = sp.expand(U(2 * m + 1) - (2 * m + 2))
        assert det_so_odd == sos_so_odd == target_so_odd

        q_o_odd_neg = sp.expand((y + 2) * sum(V(r) ** 2 for r in range(m + 1)))
        target_o_odd_neg = sp.expand(U(2 * m + 1) + (2 * m + 2))
        assert q_o_odd_neg == target_o_odd_neg
        assert sp.expand((det_so_odd + q_o_odd_neg) / 2) == sp.expand(U(2 * m + 1))

    return {
        "U_d": True,
        "USp_2m": True,
        "SO_2m": True,
        "O_2m_neg": True,
        "SO_2m_plus_1": True,
        "O_2m_plus_1_neg": True,
        "component_resurrection": True,
    }


# ============================================================================
# 2. EXACT STURM REAL-ROOT COUNTS FOR SU(d), SO(d), USp(2m) (THEOREM 3.1)
# ============================================================================

def exact_real_root_count(expr: sp.Expr, var: sp.Symbol) -> int:
    """Exact real root count (with multiplicity) via squarefree decomposition + Sturm."""
    P = sp.Poly(sp.expand(expr), var)
    return int(sum(mult * sp.count_roots(fac) for fac, mult in P.sqf_list()[1]))


def verify_su_exact_mod12_law(max_d: int = 36) -> Dict[int, int]:
    """Certify Theorem 3.1(b) via exact Sturm sequences for all d in 2..max_d:
    N_R(Q_{SU(d)}) = 2*floor((d-3)/6) + 1 (odd d), 4*floor((d+4)/12) (even d),
    and verify exact roots y = +-sqrt(3) when d == 8 (mod 12)."""
    y = sp.Symbol("y")
    out: Dict[int, int] = {}
    for d in range(2, max_d + 1):
        expr = sp.expand(sp.chebyshevu(d, y / 2) + 2 * ((-1) ** d))
        rc = exact_real_root_count(expr, y)
        pred = (2 * ((d - 3) // 6) + 1) if (d % 2 == 1) else (4 * ((d + 4) // 12))
        assert rc == pred, f"SU({d}) real-root mismatch: {rc} vs {pred}"
        # Check exact boundary root y = sqrt(3) iff d == 8 (mod 12)
        val_sqrt3 = sp.simplify(expr.subs(y, sp.sqrt(3)))
        if d % 12 == 8:
            assert val_sqrt3 == 0, f"Expected exact root sqrt(3) at d={d}"
        else:
            assert val_sqrt3 != 0, f"Unexpected root sqrt(3) at d={d}"
        out[d] = rc
    return out


def verify_even_d_critical_thresholds(even_ds: Sequence[int] = (2, 4, 6, 8, 10, 12)) -> Dict[int, bool]:
    """Certify Theorem 4.1 exact rational real-rootedness boundary at y = 0 for even d = 2m:
    U_{2m}(y/2) + (-1)^{m+1} has all 2m roots real (double root at y=0),
    whereas U_{2m}(y/2) + (1001/1000)*(-1)^{m+1} loses 2 real roots."""
    y = sp.Symbol("y")
    out: Dict[int, bool] = {}
    for d in even_ds:
        assert d % 2 == 0
        m = d // 2
        sgn = (-1) ** (m + 1)
        at_crit = sp.expand(sp.chebyshevu(d, y / 2) + sgn)
        past_crit = sp.expand(sp.chebyshevu(d, y / 2) + sp.Rational(1001, 1000) * sgn)
        assert at_crit.subs(y, 0) == 0
        assert sp.diff(at_crit, y).subs(y, 0) == 0
        assert exact_real_root_count(at_crit, y) == d
        assert exact_real_root_count(past_crit, y) == d - 2
        out[d] = True
    return out


# ============================================================================
# 3. EXACT NON-UNICYCLIC K_4 HAAR INTEGRALS VIA 5-DESIGNS (THEOREM 5.1)
# ============================================================================

def verify_hurwitz_2T_and_D6_quadratures() -> Dict[str, bool]:
    """Certify that the 24 Hurwitz units (2T subset SU(2)) form an exact degree-5
    Haar quadrature on SU(2) and the dihedral group D_6 (12 elements in Q(sqrt(3)))
    forms an exact degree-5 Haar quadrature on O(2)."""
    I = sp.I
    H24 = []
    for s in (1, -1):
        H24.append((sp.Integer(s), sp.Integer(0)))
        H24.append((s * I, sp.Integer(0)))
        H24.append((sp.Integer(0), sp.Integer(s)))
        H24.append((sp.Integer(0), s * I))
    for s0, s1, s2, s3 in itertools.product((1, -1), repeat=4):
        H24.append(
            (
                sp.Rational(s0, 2) + sp.Rational(s1, 2) * I,
                sp.Rational(s2, 2) + sp.Rational(s3, 2) * I,
            )
        )
    assert len(H24) == 24
    for deg in range(6):
        for p in range(deg + 1):
            for q in range(deg - p + 1):
                for r in range(deg - p - q + 1):
                    s = deg - p - q - r
                    avg = sp.simplify(
                        sum(
                            (a**p) * (sp.conjugate(a) ** q) * (b**r) * (sp.conjugate(b) ** s)
                            for a, b in H24
                        )
                        / 24
                    )
                    expected = (
                        sp.Rational(math.factorial(p) * math.factorial(r), math.factorial(p + r + 1))
                        if (p == q and r == s)
                        else sp.Integer(0)
                    )
                    assert avg == expected

    s3 = sp.sqrt(3)
    angles_6 = [
        (sp.Integer(1), sp.Integer(0)),
        (sp.Rational(1, 2), s3 / 2),
        (sp.Rational(-1, 2), s3 / 2),
        (sp.Integer(-1), sp.Integer(0)),
        (sp.Rational(-1, 2), -s3 / 2),
        (sp.Rational(1, 2), -s3 / 2),
    ]
    for p_deg in range(6):
        for q_deg in range(6 - p_deg):
            avg = sp.simplify(sum((c**p_deg) * (s**q_deg) for c, s in angles_6) / 6)
            if p_deg % 2 == 1 or q_deg % 2 == 1:
                exp_v = sp.Integer(0)
            else:
                k = (p_deg + q_deg) // 2
                exp_v = sp.Rational(
                    math.factorial(p_deg) * math.factorial(q_deg),
                    (4**k) * math.factorial(p_deg // 2) * math.factorial(q_deg // 2) * math.factorial(k),
                )
            assert avg == exp_v
    return {"hurwitz_2T_deg5": True, "dihedral_D6_deg5": True}


def verify_unweighted_K4_exact_polynomials() -> Dict[str, sp.Expr]:
    """Certify Theorem 5.1(c) on unweighted K_4 in exact symbolic arithmetic:
    P_{K_4, O(2)}(x)  = mu_{K_4}(x)^2 - (4x^2 + 3)  (8/8 real roots),
    P_{K_4, SU(2)}(x) = mu_{K_4}(x)^2 + (4x^2 + 3)  (0/8 real roots, >= 3),
    P_{K_4, SO(2)}(x) = mu_{K_4}(x)^2 + 2*(4x^2 + 3) (0/8 real roots, >= 6)."""
    x, z1, z2, z3 = sp.symbols("x z1 z2 z3")

    # 1. Exact P_{K_4, SO(2)}(x) via Laurent constant term
    def det_K4_u1(a: sp.Expr, b: sp.Expr, c: sp.Expr) -> sp.Expr:
        M = sp.Matrix(
            [
                [x, -1, -1, -1],
                [-1, x, -a, -b],
                [-1, -1 / a, x, -c],
                [-1, -1 / b, -1 / c, x],
            ]
        )
        return sp.expand(M.det())

    prod_so2 = sp.expand(det_K4_u1(z1, z2, z3) * det_K4_u1(1 / z1, 1 / z2, 1 / z3))
    poly_so2 = sp.Poly(sp.expand(prod_so2 * (z1**4 * z2**4 * z3**4)), z1, z2, z3)
    P_SO2 = sp.expand(poly_so2.coeff_monomial((4, 4, 4)))

    # 2. Exact P_{K_4, SU(2)}(x) via Hurwitz 2T (24 elements; 7 finite-group conjugacy
    #    classes merge into 5 ambient SU(2)-conjugacy/trace orbits 1+1+6+8+8, valid because
    #    the inner degree-5 quadrature over (W2,W3) equals the continuous SU(2)^2 Haar integral
    #    which is invariant under ambient SU(2)-conjugation of W1) in ZZ_I
    I = sp.I
    H24 = []
    for s in (1, -1):
        H24.append((sp.Integer(s), sp.Integer(0)))
        H24.append((s * I, sp.Integer(0)))
        H24.append((sp.Integer(0), sp.Integer(s)))
        H24.append((sp.Integer(0), s * I))
    for s0, s1, s2, s3 in itertools.product((1, -1), repeat=4):
        H24.append(
            (
                sp.Rational(s0, 2) + sp.Rational(s1, 2) * I,
                sp.Rational(s2, 2) + sp.Rational(s3, 2) * I,
            )
        )
    reps = [
        (1, (sp.Integer(1), sp.Integer(0))),
        (1, (sp.Integer(-1), sp.Integer(0))),
        (6, (I, sp.Integer(0))),
        (8, (sp.Rational(1, 2) + sp.Rational(1, 2) * I, sp.Rational(1, 2) + sp.Rational(1, 2) * I)),
        (8, (sp.Rational(-1, 2) + sp.Rational(1, 2) * I, sp.Rational(1, 2) + sp.Rational(1, 2) * I)),
    ]

    def mk2(a: sp.Expr, b: sp.Expr) -> List[List[ZZ_I]]:
        a2, b2 = sp.expand(2 * a), sp.expand(2 * b)
        ar, ai = int(sp.re(a2)), int(sp.im(a2))
        br, bi = int(sp.re(b2)), int(sp.im(b2))
        return [[ZZ_I(ar, ai), ZZ_I(br, bi)], [ZZ_I(-br, bi), ZZ_I(ar, -ai)]]

    def dag2(M: List[List[ZZ_I]]) -> List[List[ZZ_I]]:
        return [
            [ZZ_I(M[0][0].x, -M[0][0].y), ZZ_I(M[1][0].x, -M[1][0].y)],
            [ZZ_I(M[0][1].x, -M[0][1].y), ZZ_I(M[1][1].x, -M[1][1].y)],
        ]

    H24_m = [(mk2(a, b), dag2(mk2(a, b))) for a, b in H24]
    reps_m = [(wt, mk2(a, b), dag2(mk2(a, b))) for wt, (a, b) in reps]
    Z0, M2 = ZZ_I(0, 0), ZZ_I(-2, 0)

    vals_su2: Dict[int, sp.Rational] = {}
    for xv in (0, 1, 2, 3, 4):
        X2 = ZZ_I(2 * xv, 0)
        tot = ZZ_I(0, 0)
        for wt, W1, W1d in reps_m:
            for W2, W2d in H24_m:
                for W3, W3d in H24_m:
                    rows = [
                        [X2, Z0, M2, Z0, M2, Z0, M2, Z0],
                        [Z0, X2, Z0, M2, Z0, M2, Z0, M2],
                        [M2, Z0, X2, Z0, -W1[0][0], -W1[0][1], -W2[0][0], -W2[0][1]],
                        [Z0, M2, Z0, X2, -W1[1][0], -W1[1][1], -W2[1][0], -W2[1][1]],
                        [M2, Z0, -W1d[0][0], -W1d[0][1], X2, Z0, -W3[0][0], -W3[0][1]],
                        [Z0, M2, -W1d[1][0], -W1d[1][1], Z0, X2, -W3[1][0], -W3[1][1]],
                        [M2, Z0, -W2d[0][0], -W2d[0][1], -W3d[0][0], -W3d[0][1], X2, Z0],
                        [Z0, M2, -W2d[1][0], -W2d[1][1], -W3d[1][0], -W3d[1][1], Z0, X2],
                    ]
                    tot += ZZ_I(wt, 0) * DomainMatrix(rows, (8, 8), ZZ_I).det()
        assert tot.y == 0
        vals_su2[xv] = sp.Rational(tot.x, (2**8) * (24**3))

    # Since -I in SU(2), P_{K_4, SU(2)}(-x) = P_{K_4, SU(2)}(x) (even monic degree 8)
    u_s = sp.Symbol("u")
    pts_su2 = [(sp.Integer(xv**2), vals_su2[xv] - sp.Integer(xv**8)) for xv in (0, 1, 2, 3)]
    P_SU2 = sp.expand(x**8 + sp.interpolate(pts_su2, u_s).subs(u_s, x**2))
    assert P_SU2.subs(x, 4) == vals_su2[4]

    # 3. Exact P_{K_4, O(2)}(x) via D_6 (12 elements; 6 finite-group conjugacy classes
    #    merge into 5 ambient O(2)-conjugacy orbits 1+1+2+2+6, valid because the inner
    #    degree-5 quadrature over (W2,W3) equals the continuous O(2)^2 Haar integral)
    s3 = sp.sqrt(3)
    angles_6 = [
        (sp.Integer(1), sp.Integer(0)),
        (sp.Rational(1, 2), s3 / 2),
        (sp.Rational(-1, 2), s3 / 2),
        (sp.Integer(-1), sp.Integer(0)),
        (sp.Rational(-1, 2), -s3 / 2),
        (sp.Rational(1, 2), -s3 / 2),
    ]
    D6_mats = []
    for c, s in angles_6:
        D6_mats.append(sp.Matrix([[c, -s], [s, c]]))
        D6_mats.append(sp.Matrix([[c, s], [s, -c]]))
    D6_reps = [
        (1, sp.Matrix([[1, 0], [0, 1]])),
        (1, sp.Matrix([[-1, 0], [0, -1]])),
        (2, sp.Matrix([[sp.Rational(1, 2), -s3 / 2], [s3 / 2, sp.Rational(1, 2)]])),
        (2, sp.Matrix([[sp.Rational(-1, 2), -s3 / 2], [s3 / 2, sp.Rational(-1, 2)]])),
        (6, sp.Matrix([[1, 0], [0, -1]])),
    ]
    I2 = sp.eye(2)
    vals_o2: Dict[int, sp.Expr] = {}
    for xv in (0, 1, 2, 3, 4):
        tot_o = sp.Integer(0)
        for wt, W1 in D6_reps:
            for W2 in D6_mats:
                for W3 in D6_mats:
                    H = sp.BlockMatrix(
                        [
                            [xv * I2, -I2, -I2, -I2],
                            [-I2, xv * I2, -W1, -W2],
                            [-I2, -W1.T, xv * I2, -W3],
                            [-I2, -W2.T, -W3.T, xv * I2],
                        ]
                    ).as_explicit()
                    tot_o += wt * H.det()
        vals_o2[xv] = sp.simplify(tot_o / (12**3))
    pts_o2 = [(sp.Integer(xv**2), vals_o2[xv] - sp.Integer(xv**8)) for xv in (0, 1, 2, 3)]
    P_O2 = sp.expand(x**8 + sp.interpolate(pts_o2, u_s).subs(u_s, x**2))
    assert P_O2.subs(x, 4) == vals_o2[4]

    # 4. Exact P_{K_4, O(2)^-}(x) via the 6 reflections in D_6 (exact degree-5 Haar quadrature
    #    on O(2)^-; spanning-star gauge preserves det = (-1)^3 = -1 on all 3 triangle edges)
    R6_mats = [sp.Matrix([[c, s], [s, -c]]) for c, s in angles_6]
    vals_oneg: Dict[int, sp.Expr] = {}
    for xv in (0, 1, 2, 3, 4):
        tot_n = sp.Integer(0)
        for W1 in R6_mats:
            for W2 in R6_mats:
                for W3 in R6_mats:
                    H = sp.BlockMatrix(
                        [
                            [xv * I2, -I2, -I2, -I2],
                            [-I2, xv * I2, -W1, -W2],
                            [-I2, -W1.T, xv * I2, -W3],
                            [-I2, -W2.T, -W3.T, xv * I2],
                        ]
                    ).as_explicit()
                    tot_n += H.det()
        vals_oneg[xv] = sp.simplify(tot_n / (6**3))
    pts_oneg = [(sp.Integer(xv**2), vals_oneg[xv] - sp.Integer(xv**8)) for xv in (0, 1, 2, 3)]
    P_O2Neg = sp.expand(x**8 + sp.interpolate(pts_oneg, u_s).subs(u_s, x**2))
    assert P_O2Neg.subs(x, 4) == vals_oneg[4]

    mu_K4 = x**4 - 6 * x**2 + 3
    cyc_excess = 4 * x**2 + 3
    assert P_O2 == sp.expand(mu_K4**2 - cyc_excess)
    assert P_SU2 == sp.expand(mu_K4**2 + cyc_excess)
    assert P_SO2 == sp.expand(mu_K4**2 + 2 * cyc_excess)
    assert P_O2Neg == sp.expand(mu_K4**2 - 4 * (4 * x**2) + 2 * 3)

    assert exact_real_root_count(P_O2, x) == 8
    assert exact_real_root_count(P_SU2, x) == 0
    assert exact_real_root_count(P_SO2, x) == 0
    assert exact_real_root_count(P_O2Neg, x) == 4

    # 5. Exact even-cycle C_4 counterexample for i.i.d. O(2)^- (det(W) = (-1)^4 = +1 -> SO(2))
    P_C4_O2Neg = sp.expand((2 * sp.chebyshevt(4, x / 2)) ** 2 + 2)
    assert P_C4_O2Neg == sp.expand((x**4 - 4 * x**2 + 2) ** 2 + 2)
    assert exact_real_root_count(P_C4_O2Neg, x) == 0

    return {"P_O2": P_O2, "P_SU2": P_SU2, "P_SO2": P_SO2, "P_O2Neg": P_O2Neg, "P_C4_O2Neg": P_C4_O2Neg}


def run_all_verifications() -> None:
    violations = audit_zero_float_ast()
    assert not violations, f"AST zero-float audit failed: {violations}"

    verify_cycle_reduction()
    verify_weyl_andreief_and_four_chebyshev(max_m=7)
    verify_su_exact_mod12_law(max_d=36)
    verify_even_d_critical_thresholds()
    verify_hurwitz_2T_and_D6_quadratures()
    verify_unweighted_K4_exact_polynomials()

    print("ZERO_FLOAT_AST_CLEAN")
    print("VERIFIED_ALL_FOUR_CHEBYSHEV_LIE_GAUGE_THEOREMS_EXACTLY!")


if __name__ == "__main__":
    run_all_verifications()
