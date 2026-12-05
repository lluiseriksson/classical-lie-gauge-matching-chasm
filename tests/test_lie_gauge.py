"""Pytest wrapper for the AST-audited zero-float Classical Lie Gauge Matching suite.
Works both from repo layout (scripts/) and AIRR package layout (python/tests/)."""

from __future__ import annotations

import sys
from pathlib import Path

_HERE = Path(__file__).resolve().parent
for _cand in (_HERE.parent / "scripts", _HERE.parent, _HERE):
    if (_cand / "verify_lie_gauge.py").is_file():
        if str(_cand) not in sys.path:
            sys.path.insert(0, str(_cand))
        break

import verify_lie_gauge as mod


def test_ast_zero_float() -> None:
    assert mod.audit_zero_float_ast() == []


def test_cycle_reduction_and_four_chebyshev() -> None:
    assert all(mod.verify_cycle_reduction().values())
    assert all(mod.verify_weyl_andreief_and_four_chebyshev(max_m=7).values())


def test_su_exact_mod12_real_root_law() -> None:
    out = mod.verify_su_exact_mod12_law(max_d=36)
    assert out[2] == 0 and out[4] == 0 and out[6] == 0
    assert out[3] == 1 and out[7] == 1 and out[8] == 4
    assert out[18] == 4 and out[20] == 8 and out[36] == 12


def test_even_d_critical_thresholds() -> None:
    assert all(mod.verify_even_d_critical_thresholds().values())


def test_k4_five_designs_and_exact_collapse() -> None:
    assert all(mod.verify_hurwitz_2T_and_D6_quadratures().values())
    res = mod.verify_unweighted_K4_exact_polynomials()
    assert res["P_O2"] is not None and res["P_SU2"] is not None and res["P_SO2"] is not None
