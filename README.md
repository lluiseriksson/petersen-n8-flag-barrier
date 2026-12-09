# Exact-Rational Dual Barrier for Order-8 Flag Algebras on the Petersen Inducibility Conjectures

Companion artifacts (exact rational certificate, pure-integer zero-float verifier, AST auditor, and standalone Lean 4.36.0 formal kernel) for:

> **An Exact-Rational Dual Barrier for Order-8 Flag Algebras on the Petersen Inducibility Conjectures**  
> Lluís Eriksson (December 2026)

## Main Result

We construct a **single** explicit rational probability distribution $x^*_{\mathrm{bh}} \in \Delta(\mathcal{G}_8^{\mathrm{bh}}) \cap \mathbb{Q}_{\ge 0}^{12346}$, supported exclusively on $2{,}230$ bull-free and house-free $8$-vertex graphs, whose averaged Flag Algebra moment matrices $M_\sigma(x^*_{\mathrm{bh}}) \succeq 0$ are certified positive semidefinite in exact integer arithmetic across **all $170$ order-$8$ Flag Algebra types** ($k \in \{0,2,4,6\}$) and simultaneously satisfy $\langle x^*_{\mathrm{bh}}, d_{F_{26}} \rangle > 480/11111$ and $\langle x^*_{\mathrm{bh}}, d_{F_{47}} \rangle > 480/11111$. Consequently, unconditionally:

$$\mathrm{SDP}_8(F_{26}) \;\ge\; \mathrm{SDP}_8^{\mathrm{bh}}(F_{26}) \;>\; \frac{480}{11111} \;=\; \lambda_{\mathrm{bh}}(F_{26}), \qquad \mathrm{SDP}_8(F_{47}) \;\ge\; \mathrm{SDP}_8^{\mathrm{bh}}(F_{47}) \;>\; \frac{480}{11111}.$$

## Repository Contents

- `PetersenInducibility.lean` — Standalone Lean 4.36.0 (`Init`-only, zero Mathlib, `-DwarningAsError=true`, `0 sorry`, standard axioms only, zero `Lean.ofReduceBool`) formalizing the Petersen $6$-vertex subgraph census (`60` copies of $F_{26}$ and $F_{47}$ $\to 480/11111$), `ldlt_quadratic_nonneg`, `gershgorin_quadratic_nonneg`, `ldlt_plus_gershgorin_psd`, `psd_trace_inner_nonneg`, and `dual_barrier_impossibility`.
- `petersen_n8_bh_barrier_exact_q.json` (187.1 KB) — Compact exact integer certificate (`2,230` nonzero integer weights `X_int[g]`, $80$-digit denominator `W`, and per-block `eta`, `sl_exp` parameters).
- `verify_petersen_n8_barrier_exact_q.py` — 100% standalone, zero-float, zero-dependency Python 3 verifier (`AST = (0,0,0)` + `0` true divisions `/`) checking bull/house-freeness, independent $F_{26}/F_{47}$ counts, exact $\mathbb{Z}$ excesses, and exact integer $L D L^\top$ + strict Gershgorin diagonal dominance across all $170/170$ types.
- `audit_ast_zero_float.py` — Strict AST zero-float and zero-scientific-import auditor.
- `x_pet_exact_n8.json` — Exact rational $8$-vertex subgraph densities of $\mathrm{Pet}^{\odot\infty}$ (`1,875` active graphs, common $23$-digit denominator).
- `build_interior_u_bh.c` — C generator for the exact uniform blow-up mixture `u_bh` over all $495$ bull-free and house-free $7$-vertex graphs.
- `step15_build_exact_barrier_q.py` — Exact-integer certificate builder.
- `paper/petersen_n8_barrier.tex` & `paper/petersen_n8_barrier.pdf` — Full manuscript.

## Quick Verification

```bash
# 1. Formal Lean 4.36.0 kernel (0 warnings, 0 sorry)
lean -DwarningAsError=true PetersenInducibility.lean

# 2. Strict AST (0,0,0) zero-float audit
python3 audit_ast_zero_float.py verify_petersen_n8_barrier_exact_q.py

# 3. Full 170-type pure-integer verification (requires generated graphs_n8.bin & flags_n8_*.bin)
python3 verify_petersen_n8_barrier_exact_q.py petersen_n8_bh_barrier_exact_q.json 6
```

## License

MIT License.
