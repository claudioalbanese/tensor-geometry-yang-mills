# `YangMills`: Lean 4 companion of *The Tensor Geometry of Yang–Mills*

The finite and algebraic statements on which Theorem 11.1 of the paper rests.
Toolchain `leanprover/lean4:v4.34.1`, Mathlib pinned at
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

Build:

```
lake exe cache get                 # once
lake build
lake env lean YangMills/Audit.lean # axiom audit
```

See `FORMALISATION.md` for what is formalised and what remains.

## Module map

| module | statement of the paper | declaration |
|---|---|---|
| `YangMills.Basic` | the finite lattice: torus, links, plaquettes | `Torus`, `Link`, `Plaquette`, `plaqLinks` |
| | masks (even link sets mod 2) | `IsMask` |
| | the plaquette toggle | `toggle` |
| | `∂P` is a mask | `plaqLinks_isMask` |
| | masks are closed under `△` | `even_incidence_symmDiff` |
| | the toggle preserves masks | `isMask_toggle` |
| `YangMills.Dressing` | the block splitting `P ⊕ Q`, Riccati map | `blockH`, `riccati`, `graphVec` |
| | the invariant-graph lemma | `invariant_graph` |
| `YangMills.Grading` | one step of `B'` moves a link by one level | `Step` |
| | `N`-fold reachability | `Reach`, `reach_trans` |
| | reachability bound `b ≤ a + N` | `reach_le` |
| | from the vacuum, `N` steps reach level `≤ N` | `reach_zero_le` |
| `YangMills.SUn` | the level `d(λ) = ∑ pᵢ` is the first row length | `level_eq_firstRow` |
| | `SU(2)`: `C₂ = d(d+2)/4` | `casimir2_sl2` |
| | the arithmetic price `(2k+1)/8` | `su2_ramp`, `su2_ramp_sum` |
| | `SU(3)`: closed form, values, non-monotonicity | `casimir2_su3`, `su3_casimir_values`, `su3_not_monotone` |
| | `SU(3)` floor at level `k` | `su3_floor_even`, `su3_floor_odd` |
| | `SU(4)` floor at `k = 1,2,3,4` | `casimir2_su4_form`, `su4_floor_one` … `su4_floor_four` |
| `YangMills.Simple` | the step lemma for a compact simple group | `step_le` |
| | `G₂`: Casimir and floor | `c2G2`, `g2_casimir`, `g2_floor_one` … `g2_floor_four` |
| `YangMills.Cut` | the level cut as a finite matrix: `K(λ) = A + λ B'` | `Cut`, `K` |
| | its spectrum, ground energy, gap | `eigs`, `ground`, `gap` |
| `YangMills.Audit` | axiom audit | `#print axioms` |

## Audit

Every certified declaration depends only on `propext`, `Classical.choice`,
`Quot.sound` — no `sorry`, no extra axioms.  The output of
`lake env lean YangMills/Audit.lean` is in `FORMALISATION.md`.
