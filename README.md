# The Four-Chebyshev Sum-of-Squares Collapse of Haar Gauge Matching Polynomials Across Classical Compact Lie Groups

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
**Contact:** `editor@airr.science`
**License:** MIT (code & Lean 4 formalization); CC-BY-4.0 (manuscript)

## Overview

Hall, Puder, and Sawin (2018) proved that the expected characteristic polynomial $P_{G,\Gamma}(x)=\mathbb{E}_{U\sim\mathrm{Haar}(\Gamma)^E}[\det(xI_{d|V|}-H_G(U))]$ of a Haar-random $d$-dimensional gauge connection is universally real-rooted whenever $\Gamma\in\{\mathrm{U}(d),\mathrm{O}(d)\}$. This repository provides the manuscript, standalone Lean 4.36.0 formalization, and AST-audited zero-float symbolic verification suite proving that universal real-rootedness collapses across all non-reflected classical compact Lie groups ($\mathrm{SU}(d), \mathrm{SO}(d), \mathrm{O}(d)^-, \mathrm{USp}(2m)$) via a **Four-Chebyshev Sum-of-Squares Collapse**:

1. **Four-Chebyshev Weyl–Andréief–Cauchy–Binet Identities (Theorem 2.1):**
   - $Q_{\mathrm{U}(d)}(y) = Q_{\mathrm{O}(d)}(y) = U_d(y/2)$
   - $Q_{\mathrm{SU}_\theta(d)}(y) = U_d(y/2) + 2(-1)^d\cos\theta$
   - $Q_{\mathrm{USp}(2m)}(y) = \sum_{r=0}^m U_r(y/2)^2 = \frac{U_{2m+2}(y/2)-(2m+3)}{y^2-4} \ge 1$
   - $Q_{\mathrm{SO}(2m)}(y) = 2 + 4\sum_{r=1}^m T_r(y/2)^2 = U_{2m}(y/2) + (2m+1) \ge 2$
   - $Q_{\mathrm{O}(2m)^-}(y) = (y^2-4)\sum_{r=0}^{m-1} U_r(y/2)^2 = U_{2m}(y/2) - (2m+1)$
   - $Q_{\mathrm{SO}(2m+1)}(y) = (y-2)\sum_{r=0}^m W_r(y/2)^2 = U_{2m+1}(y/2) - (2m+2)$
   - $Q_{\mathrm{O}(2m+1)^-}(y) = (y+2)\sum_{r=0}^m V_r(y/2)^2 = U_{2m+1}(y/2) + (2m+2)$
   - **Component-Average Resurrection:** $\frac{1}{2}(Q_{\mathrm{SO}(d)} + Q_{\mathrm{O}(d)^-}) = U_d(y/2) = Q_{\mathrm{O}(d)}(y)$.
2. **Exact $\mathrm{SU}(d)$ Mod-12 One-Third Law (Theorem 3.1):**
   - $N_{\mathbb{R}}(Q_{\mathrm{SU}(d)}) = 2\lfloor(d-3)/6\rfloor + 1$ ($d$ odd) and $4\lfloor(d+4)/12\rfloor$ ($d$ even), satisfying $d - 6 \le 3N_{\mathbb{R}}(Q_{\mathrm{SU}(d)}) \le d + 4$ for all $d \ge 2$.
3. **Exact Phase Boundaries (Theorem 4.1):**
   - Real-rootedness holds whenever holonomy bias $|\gamma_{\mathrm{hol}}| \le \frac{1}{d+1}$ (per-edge $|\gamma|\le(d+1)^{-1/\ell}$ on $C_\ell$) for $\mathrm{O}(d)^{(\gamma)}$ and $|\cos\theta| \le \frac{1}{2}$ (one-third of the unit circle) for $\mathrm{SU}_\theta(d)$, sharp at $y=0$ for every even $d$.
4. **Universal Forest vs. Non-Forest Dichotomy & Exact Unweighted $K_4$ Collapse (Theorem 5.1):**
   - $P_{K_4,\Gamma}(x) = \mu_{K_4}(x)^2 + \kappa(\Gamma)(4x^2+3)$ for $\Gamma\in\{\mathrm{U}(2),\mathrm{O}(2),\mathrm{SU}(2),\mathrm{SO}(2)\}$ ($\kappa=-1,+1,+2$; $8,0,0$ real roots), while $\mathrm{O}(2)^-$ exhibits a parity split $P_{K_4,\mathrm{O}(2)^-}(x) = \mu_{K_4}(x)^2 - 4(4x^2) + 2(3)$ ($4/8$ real roots) and fails on every even cycle ($P_{C_4,\mathrm{O}(2)^-}(x) = (x^4-4x^2+2)^2 + 2 \ge 2$).

## Verification

### 1. Standalone Lean 4.36.0 (28 theorems, zero `sorry`, core axioms only)
```bash
lean -DwarningAsError=true -o lean/ClassicalLieGaugeMatching.olean lean/ClassicalLieGaugeMatching.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean
```

### 2. Zero-Float Exact Symbolic Python / SymPy Suite
```bash
python scripts/verify_lie_gauge.py
pytest -q tests/test_lie_gauge.py
```

## Repository Structure
- `paper/main.tex`, `paper/main.pdf`: Full manuscript (CC-BY-4.0)
- `lean/ClassicalLieGaugeMatching.lean`: Standalone Lean 4.36.0 formalization (28 theorems, zero external dependencies)
- `lean/AuditAxioms.lean`: Axiom audit confirming standard core axioms only
- `scripts/verify_lie_gauge.py`: AST-audited zero-float exact symbolic verifier
- `tests/test_lie_gauge.py`: `pytest` test suite
