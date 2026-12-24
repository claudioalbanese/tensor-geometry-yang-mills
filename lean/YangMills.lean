import YangMills.Basic
import YangMills.Dressing
import YangMills.Grading
import YangMills.SUn
import YangMills.Simple
import YangMills.Cut

/-!
# `YangMills`

Lean companion of *The Tensor Geometry of Yang–Mills*: the finite statements on
which Theorem 11.1 rests (see `FORMALISATION.md` for the formalisation plan).

* `YangMills.Basic`    -- the finite lattice: torus, links, plaquettes, masks, toggles
* `YangMills.Dressing` -- the invariant-graph (Riccati) lemma of the block step
* `YangMills.Grading`  -- the level grading: one step moves a link by one column
* `YangMills.SUn`      -- `SU(n)`: the level `d = ℓ₁`, the Casimir, its floor
* `YangMills.Simple`   -- general compact simple `G`: the step lemma, the `G₂` floor
* `YangMills.Cut`      -- the level cut as a finite matrix: `K(λ)`, spectrum, gap
* `YangMills.Audit`    -- `#print axioms`
-/
