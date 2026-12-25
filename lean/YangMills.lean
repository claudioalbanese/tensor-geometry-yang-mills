import YangMills.Basic
import YangMills.Animals
import YangMills.ToggleAlgebra
import YangMills.DressingSeries
import YangMills.Sectors
import YangMills.Toggle
import YangMills.Dressing
import YangMills.Clock
import YangMills.CombesThomas
import YangMills.Grading
import YangMills.SUn
import YangMills.Simple
import YangMills.Circuits
import YangMills.Cut
import YangMills.LevelCut
import YangMills.Floors
import YangMills.FloorRank2
import YangMills.FloorRank3
import YangMills.FloorRank4
import YangMills.Perturb
import YangMills.Growth
import YangMills.Branch
import YangMills.Variational
import YangMills.Flow
import YangMills.FlowUp
import YangMills.Spin
import YangMills.CutSub
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.CGSecond
import YangMills.CGDet
import YangMills.CGGen
import YangMills.CGThird
import YangMills.KerE
import YangMills.CGStr
import YangMills.WeightSpace
import YangMills.PieceWeight
import YangMills.CGKer
import YangMills.WeightProj
import YangMills.CGComplete

/-!
# `YangMills`

Lean companion of *The mass of Yang--Mills*.

* `YangMills.Basic`    -- lattices, links, plaquettes, masks, toggles
* `YangMills.Animals`  -- animals: the mod-2 boundary, the animal toggle, the size count of the anchor case
* `YangMills.ToggleAlgebra` -- the toggle algebra of the dressing: `τ_γ` creates the excitation `γ` from the vacuum, acts on its support, commutes on disjoint supports, and its linear form
* `YangMills.DressingSeries` -- the dressing equation as a formal power series: the expansion of `e^{-D} H e^{D}` and the recursion for the coefficients `D_{n+1}`
* `YangMills.Sectors`  -- cut characters and their toggle invariance
* `YangMills.Toggle`   -- the sign gauge for a plaquette toggle
* `YangMills.Dressing` -- the invariant-graph (Riccati) lemma
* `YangMills.Clock`    -- the one-plaquette clock spectrum
* `YangMills.CombesThomas` -- finite-dimensional Combes--Thomas estimate
* `YangMills.Grading`  -- the level grading: one step moves a link by one column
* `YangMills.SUn`      -- `SU(n)`: the level `d = ℓ₁`, the Casimir, its floor
* `YangMills.Simple`   -- general compact simple `G`: the step lemma, the `G₂` floor
* `YangMills.Circuits` -- closure of the circuit algebra for `SU(2)`
* `YangMills.Cut`      -- the level cut as a finite matrix: `K(λ)`, spectrum, gap
* `YangMills.LevelCut` -- the coefficient of `λ^k` only connects level `≤ k`
* `YangMills.Floors`   -- the `C₂` floors of `Sp(2)`, `Sp(3)`, `SO(7)`, `F₄`
* `YangMills.FloorRank2` -- the `C₂` floor at every level for `Sp(2)` and `G₂`
* `YangMills.FloorRank3` -- the `C₂` floor at every level for `Sp(3)` and `SO(7)`
* `YangMills.FloorRank4` -- the `C₂` floor at every level for `F₄` and `SU(4)`
* `YangMills.Perturb`  -- the perturbative level bound and the cut for `e_k`, `v_k`
* `YangMills.Growth`   -- the Catalan majorant and the convergence radius
* `YangMills.Branch`   -- bounds and uniqueness of the eigenpair in the window
* `YangMills.Variational` -- the Rayleigh principle at the branch, Lipschitz in `λ`
* `YangMills.Flow`     -- the flow: m(λ) = 2 μ(λ)/√λ, halving point
* `YangMills.FlowUp`   -- the halving point at the upper (zero-gap) end of the flow
* `YangMills.Spin`    -- the spin-j space: binary forms of degree j, dim j+1, sl2
* `YangMills.CutSub`  -- the cut as a subspace: invariance, eigenvector in the cut
* `YangMills.Tensor`  -- diagonal sl2 on a tensor square; highest weight j+k
* `YangMills.CG`     -- Clebsch-Gordan: V_{j+k} injects into V_j tensor V_k
* `YangMills.CGDecomp` -- the graded piece `V_j ⊗ V_k`: monomial basis, dimension, the second highest weight not in the range of `cgMap`, the multiplicity-free dimension count
* `YangMills.CGSecond` -- the second Clebsch-Gordan summand: the `tensorF`-string through `nextHigh` is an `sl₂`-submodule isomorphic to `V_{j+k-2}`, disjoint from `range (cgMap)`
* `YangMills.CGDet`    -- the determinant vector `X 0 ⊗ X 1 − X 1 ⊗ X 0` and the third highest-weight vector `nextHigh₂` (weight `j+k-4`), not in `range (cgMap)`
* `YangMills.CGGen`    -- the general highest-weight vectors: `detPow r = D^r`, `topVec j k r = D^r (X 0^(j-r) ⊗ X 0^(k-r))` for `r ≤ min j k`
* `YangMills.CGThird`  -- the third Clebsch-Gordan summand `V_{j+k-4} → V_j ⊗ V_k`: `cgMap₃`, equivariance, injectivity, `finrank = (j+k+1) + (j+k-3)`
* `YangMills.KerE`     -- kernels of `e`/`f` on the spin-`m` space and of `tensorE` on the Clebsch-Gordan ranges
* `YangMills.CGStr`    -- the `tensorF`-strings through `topVec j k r` and the general Clebsch-Gordan map `cgMapGen : V_{j+k-2r} → V_j ⊗ V_k` for every `r ≤ min j k`
* `YangMills.WeightSpace` -- the `tensorH`-weight spaces of the graded piece and the weight multiplicities `r + 1` at weight `j+k-2r`
* `YangMills.PieceWeight` -- weights on the graded piece, nilpotence of `tensorE`/`tensorF`, the highest-weight-vector theorem on `tensorPiece`
* `YangMills.CGKer`    -- kernels of `tensorE` on the Clebsch-Gordan summands, non-proportionality of the highest-weight vectors, pairwise disjointness of the summands
* `YangMills.WeightProj` -- the weight projections of the graded piece: monomial weight decomposition, idempotence, sum to the identity, cutting of the `tensorF`-strings
* `YangMills.CGComplete` -- completeness of the Clebsch-Gordan decomposition: the summands `range (cgMapGen j k r)` fill the graded piece, `V_j ⊗ V_k ≅ ⊕_r V_{j+k-2r}`
* `YangMills.Audit`    -- `#print axioms`
-/
