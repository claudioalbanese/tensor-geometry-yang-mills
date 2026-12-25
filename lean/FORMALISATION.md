# Roadmap: formalising Theorem 11.1

Theorem 11.1 of `paper/tensor-geometry-yang-mills.tex` has four items:
(i) the grading (the level-`L` cut is exact order by order),
(ii) the mass gap (the doubly graded dressing expansion converges),
(iii) the flow (the halving map `m(λ') = m(λ)/2`),
(iv) the continuum limit.

This file records what is formalised, what is not, and the order in which the
rest can be done.

## Dependency map: what Theorem 11.1 needs, and where it is

Each obligation of the proof is listed with the module that discharges it.
**A module that does not appear in this table is background**: it is verified
and audited, and it is kept, but it is *not* an input to the theorem.

| obligation of the proof of Theorem 11.1 | Lean |
|---|---|
| model data: torus, links, plaquettes, masks, toggles; the state space (cut characters) | `Basic`, `Sectors` |
| (i) the level `d = ℓ₁ = ∑ pᵢ`, the Casimir `C₂`, and the floor growth `eq:sn-floor`, `eq:gen-floor` | `SUn`, `Simple`, `Floors`, `FloorRank2`, `FloorRank3`, `FloorRank4` |
| (i) the cut is an order: one plaquette step moves a link by at most one column (`Step`, `Reach`, `reach_le`) | `Grading`, `Simple` (`step_le`) |
| (i) the cut is finite: finitely many weights at bounded level, with the count | `Simple` (`finite_level_set`, `card_level_set_le`, `card_level_le_choose`) |
| (i) the coefficient of `λ^k` connects only levels `≤ k`; the level-`L` cut reproduces every coefficient through `λ^L` | `LevelCut`, `Perturb` (`coefMat_trunc`, `pertE_cut`, `series_agree`) |
| (i) the cut is a finite matrix `K(λ) = A + λB'` with spectrum, ground energy and gap; the cut subspace | `Cut`, `CutSub` |
| (ii) the perturbative series exists, is unique, has the stated coefficients, and grows at most geometrically (convergence radius) | `Perturb`, `Growth` |
| (ii) the eigenpair branch is rigid, is the least eigenvalue, is simple, with the variational gap | `Branch`, `Variational`, `Cut` |
| (ii) the one-step dressing (Riccati / invariant graph); positivity of the toggle | `Dressing`, `Toggle` |
| (ii) the doubly graded dressing expansion converges, `2γ₀η < 1`, `μ > 0` | **not formalised** (Stage 4) |
| (ii) the dressing expansion: anchor initial case — animals, their boundary/toggle, the size grading of the λ-degree | `Animals` |
| (ii) the toggle algebra: τ_γ as the excitation-creating operator pinned on its support, commuting on disjoint supports | `ToggleAlgebra` |
| (ii) the dressing expansion: `e^{-D}He^{D}|0⟩=E|0⟩` order by order; recursion `D_{n+1}|0⟩ = -(H₀-E₀)^{-1}_Q Q R_n|0⟩` | `DressingSeries` |
| (iii) the halving map `m = 2μ/√λ`; both ends of the flow | `Flow`, `FlowUp` |
| (iii) differentiability of `m` and the derivative bounds | **not formalised** (input from Stage 4) |
| (iv) the continuum limit | **not formalised** (Stage 5; no Mathlib infrastructure) |

**Background, not needed for the theorem** (kept and audited; in the paper's
§11 table these rows appear below a divider marking them as background):

* `CombesThomas` — a finite-dimensional Combes–Thomas estimate.  **Not needed**: the
  note contains no Combes–Thomas estimate (the words do not occur in the `.tex`), no
  clause of Theorem 11.1 invokes one, and no module imports `CombesThomas` (only the
  index and `Audit`).  It is a tool written in an exploratory Stage-4 round, before
  the "name the clause" rule existed.
* `Circuits` — the SU(2) circuit algebra: addresses the conjecture
  `eq:tau-circuit`, which the paper states is *not* a premise of the theorem;
* `Clock` — the one-plaquette spectrum: the numbers of §4, not a proof step;
* `Spin`, `Tensor`, `CG`, `CGDecomp`, `CGSecond`, `CGDet`, `CGGen`,
  `CGThird`, `KerE`, `CGStr`, `WeightSpace`, `PieceWeight`, `CGKer`,
  `WeightProj`, `CGComplete` — the link labels and the tensor-square
  decomposition of `V_j ⊗ V_k`.  The text uses this only through the fusion
  rule `eq:sn-fusion`; the full decomposition `V_j ⊗ V_k ≅ ⊕_r V_{j+k−2r}` is
  stronger than anything the text states, and no clause of Theorem 11.1
  invokes it.

**Rule for the loop.**  A new card must name the obligation (clause and
displayed formula) of this table that it serves; a card that cannot name one
is background and is not worked on.

**What this table is, and is not.**  It records *mathematical* obligations
(a module serves a clause if its statements discharge a step of the proof of
that clause), not Lean import edges.  For reference the import graph shows the
modules imported by no other module (the endpoint statements of the library):
`Animals`, `CGComplete`, `CGThird`, `Circuits`, `Clock`, `CombesThomas`, `Cut`,
`CutSub`, `Dressing`, `DressingSeries`, `FloorRank2`, `FloorRank3`, `FloorRank4`, `FlowUp`,
`Grading`, `Sectors`, `Toggle`, `ToggleAlgebra`, `Variational`.  Of these the *tools with no
consumer* are `CombesThomas` (background) and `Clock` (the numbers of §4); the
rest are endpoint statements.

## Done

| layer | where |
|---|---|
| finite lattice: torus, links, plaquettes, masks, toggles | `YangMills.Basic` |
| cut characters and their toggle invariance | `YangMills.Sectors` |
| sign gauge of a plaquette toggle | `YangMills.Toggle` |
| the Riccati / invariant-graph lemma | `YangMills.Dressing` |
| one-plaquette clock spectrum and its gap | `YangMills.Clock` |
| finite-dimensional Combes–Thomas estimate | `YangMills.CombesThomas` |
| the one-column step, reachability `b ≤ a + N` | `YangMills.Grading` |
| level `d = ℓ₁`, Casimir `d(d+2)/4`, ramp `(2k+1)/8`, SU(3)/SU(4) Casimir values and floors | `YangMills.SUn` |
| the step lemma for a compact simple group, G₂ Casimir and floors | `YangMills.Simple` |
| the cut is finite: finitely many weights with `∑ sᵢ pᵢ ≤ M` (`sᵢ > 0`) | `YangMills.Simple` (`finite_level_set`) |
| the count of the cut: at most `∏ᵢ (⌊M/sᵢ⌋ + 1)` | `YangMills.Simple` (`card_level_set_le`) |
| the binomial count of the cut: at most `binom(⌊M/s₀⌋ + r, r)`, `sᵢ ≥ s₀ > 0` | `YangMills.Simple` (`card_level_le_choose`, `card_level_choose`) |
| closure of the circuit algebra for SU(2) | `YangMills.Circuits` |
| level cut as a finite matrix: `Cut`, `K(λ)`, spectrum, ground energy, gap | `YangMills.Cut` |
| the ground energy is attained, `μ ≥ 0`, and `μ = 0` iff the ground state is degenerate | `YangMills.Cut` (`ground_mem`, `gap_nonneg`, `gap_eq_zero_iff`) |
| the coefficient of `λ^k` in `(A + λB)^m` connects only level `≤ k` | `YangMills.LevelCut` |
| `(A + λB)^m = ∑_k λ^k • coefMat A B m k`, and the same through `λ^L` on the cut | `YangMills.LevelCut` (`sum_coefMat`, `sum_coefMat_trunc`) |
| the cut at level `L` leaves every entry of every `λ^k` coefficient, `k ≤ L`, unchanged | `YangMills.LevelCut` (`coefMat_trunc`) |
| the perturbative level bound: `v k` lives on levels `≤ k`; the cut reproduces `e k`, `v k` through `λ^L` | `YangMills.Perturb` (`supp_vk`, `series_agree`) |
| the formal solution is unique (same data at `λ = 0`, same normalisation) | `YangMills.Perturb` (`series_unique`) |
| the formal solution exists (`pertState`, `pertV`, `pertE`) and solves the recursion (`pert_rec`) | `YangMills.Perturb` |
| the cut computes the eigenvalue coefficients `e k` through `λ^L` | `YangMills.Perturb` (`pertE_cut`) |
| the low orders `e₁ = B_{i₀i₀}`, `e₂ = -∑_{x≠i₀}B_{i₀x}B_{x i₀}/(a_x - e₀)`; `(A+λB)v = ev` at every order `k ≥ 1` | `YangMills.Perturb` (`pertE_one`, `pertV_one`, `pertE_two`, `pert_order`) |
| the perturbative series is even when a sign grading exists: `e k = 0` at odd `k`, `v k` on the sign `(-1)^k s i₀` | `YangMills.Perturb` (`pert_sign_grading`) |
| the coefficients are homogeneous in `B`: `B ↦ cB` scales `e k`, `v k` by `c^k` (so `B = 0` has no higher coefficients) | `YangMills.Perturb` (`pert_scale`, `pertE_smul_zero`, `pertV_smul_zero`) |
| the eigenvalue recurrence collapses: `e (k+1) = ∑ x, B i₀ x * v k x` | `YangMills.Growth` (`pertE_step`) |
| the Catalan majorant: if `δ ≤ |a i - e₀|` (`i ≠ i₀`) and `∑ x, |B i x| ≤ β`, then `|v k i| ≤ Cat k (β/δ)^k` and `|e k| ≤ β Cat (k-1) (β/δ)^{k-1}` | `YangMills.Growth` (`pert_bound`) |
| the geometric form `|e k| ≤ β (4β/δ)^{k-1}` and absolute convergence of both series for `4β|λ| < δ` | `YangMills.Growth` (`pertE_bound_geom`, `pertV_bound_geom`, `summable_pertE`, `summable_pertV`) |
| the limits `E(λ) = ∑ e k λ^k`, `V i(λ) = ∑ v k i λ^k` solve the eigenvalue equation `E V i = a i V i + λ ∑ x, B i x V x` (summing `pert_order` against `λ^k`) | `YangMills.Growth` (`tsum_eigen_equation`) |
| the Rayleigh identity `E ∑ V i² = ∑ a i V i² + λ ∑ i ∑ x, B i x V i V x`, and `E` as the Rayleigh quotient | `YangMills.Growth` (`tsum_eigen_rayleigh`, `tsum_eigen_rayleigh_div`) |
| level repulsion: for `B` symmetric across the vacuum row with `a x > e₀`, `e₂ ≤ 0`, vanishing iff `B i₀ x = 0` off `i₀` | `YangMills.Growth` (`pertE_two_nonpos`) |
| quadratic-form bound `|Vᵀ B V| ≤ β ‖V‖²` for symmetric `B` with row `ℓ¹` norms `≤ β` | `YangMills.Growth` (`quad_form_bound`) |
| spectral location: `α ≤ a i ≤ α'` forces `E(λ) ∈ [α - |λ|β, α' + |λ|β]` for `4β|λ| < δ` | `YangMills.Growth` (`tsum_eigen_mem`) |
| the limiting eigenvector is nonzero (`|V i₀| ≥ 1/2`, `∑ V i² ≠ 0`) for `16β|λ| ≤ δ`, and the location estimate without extra hypotheses | `YangMills.Growth` (`pertV_vacuum_ge`, `pertV_norm_ne`, `tsum_eigen_mem'`) |
| the energy of a normalised eigenpair: `|e - e₀| ≤ |λ| β t` when `|v i| ≤ t`; normalisation `|v i| ≤ 1` for `|e - e₀| ≤ δ/2`, `4β|λ| < δ`; uniqueness of the normalised eigenpair with `|e - e₀| ≤ δ/2` for `8β|λ| < δ` | `YangMills.Branch` (`eigen_energy_le`, `eigen_vec_le`, `eigen_unique`) |
| the series eigenpair is the branch: `|E(λ) - e₀| ≤ δ/2` for `16β|λ| ≤ δ`, and the normalised series eigenpair is the only normalised eigenpair of `A + λB` with `|e' - e₀| ≤ δ/2` | `YangMills.Branch` (`pertE_near`, `eigen_unique_series`); `YangMills.Growth` (`tsum_abs_le_geom`) |
| `|E(λ) - e₀| ≤ |λ|β`; the branch is the **lowest** eigenvalue when `e₀ = a i₀` is the bottom of the diagonal: `E(λ) ≤` the energy of every nonzero eigenvector of `A + λB` | `YangMills.Branch` (`pertE_close`, `eigen_branch_is_least`, `eigen_at_max`, `normalise_eigen`) |
| the cut and the branch: compression lowers the row `ℓ¹` norms and preserves symmetry; the branch of the cut `A + λ P_L B P_L` is the least eigenvalue of the cut matrix; the cut's `k`-th coefficient equals the model's, with the bound `β(4β/δ)^{k-1}` uniform in `L` | `YangMills.Branch` (`compress_row_le`, `compress_symm`, `cut_branch_is_least`, `cut_bound_uniform`) |
| the ground energy of the branch is simple: any two nonzero eigenvectors with the series eigenvalue are proportional; an eigenpair with `|e' - e₀| ≤ δ/2` has `v' i₀ ≠ 0` | `YangMills.Branch` (`eigen_branch_simple`, `eigen_vacuum_ne`) |
| quantitative gap at the branch: a nonzero eigenvector not proportional to the branch has energy `≥ E(λ) + 7δ/16`; the same for the cut matrix | `YangMills.Branch` (`eigen_branch_gap`, `cut_branch_gap`, `cut_branch_simple`) |
| the cut ground energies converge to the branch: `|E_L(λ) - E(λ)| ≤ 2β|λ| r^L / (1 - r)`, `r = 4β|λ|/δ` | `YangMills.Branch` (`cut_ground_converges`) |
| item (i) at the branch in **one statement**: the series solve `(A + λB) V = E V`, `E` is the least eigenvalue, the branch is simple, and `E_L → E` | `YangMills.Branch` (`branch_summary`) |
| the **Rayleigh principle** at the branch: for symmetric `B`, `E(λ) ‖v‖² ≤ ∑ a i (v i)² + λ ∑∑ B i x v i v x` for every `v`; quotient form; equality at the series vector; the cut energy is the minimum of the *full* form over the cut subspace | `YangMills.Variational` (`rayleigh_min`, `rayleigh_min_div`, `rayleigh_attained`, `cut_rayleigh_min`) |
| `E` is **Lipschitz** in `λ`: `|E(λ) - E(λ')| ≤ β |λ - λ'|` | `YangMills.Variational` (`branch_energy_lipschitz`) |
| the **minimiser is the branch, up to scale**: a vanishing quadratic form of the PSD matrix `A + λB - E(λ)` puts `v` in its kernel, so equality in the variational bound holds iff `v = c • V(λ)` | `YangMills.Variational` (`mulVec_eq_zero_of_posSemidef`, `branchMat_sub_posSemidef`, `rayleigh_eq_iff`) |
| testing the variational bound against the vacuum vector: `E(λ) ≤ e₀ + λ B_{i₀i₀}` | `YangMills.Variational` (`branch_energy_le_vacuum`) |
| the quadratic form of a Hermitian matrix in its eigenbasis: `v ⬝ᵥ (N *ᵥ v) = ∑ j, μ_j (⟪b_j, v⟫)²` | `YangMills.Variational` (`quadForm_eigenbasis`) |
| the **quantitative variational gap**: on the orthocomplement of `V(λ)` the form of `A + λB - E(λ)` is at least `7δ/16 ‖w‖²`; strict inequality off the branch line | `YangMills.Variational` (`rayleigh_gap_form`, `rayleigh_lt_of_not_mem`) |
| the variational gap in quotient form: for `w ⊥ V(λ)`, `w ≠ 0`, the Rayleigh quotient is `≥ E(λ) + 7δ/16` | `YangMills.Variational` (`rayleigh_gap_div`) |
| the variational gap off the branch line: `q(v) - E(λ)‖v‖² ≥ (7δ/16)‖w‖²` for the orthogonal projection `w` | `YangMills.Variational` (`rayleigh_gap_proj`) |
| the gap profile of the flow `m(λ) = 2 μ(λ)/√λ`, the halving point `λ' ∈ (0, λ₀)` with `m(λ') = m(λ₀)/2` (IVT on `(0, λ₀)` with the two endpoint limits), unique under strict monotonicity | `YangMills.Flow` (`halvingMap`, `exists_halving_point`, `halving_point_unique`, `existsUnique_halving_point`) |
| evenness of the series when a sign grading exists: odd coefficients of diagonal entries vanish | `YangMills.LevelCut` (`coefMat_parity`, `coefMat_diag_odd_zero`) |
| the Casimir floors at `k = 1,2,3,4` and `C₂(adj) = h∨` for `Sp(2)`, `Sp(3)`, `SO(7)`, `F₄` | `YangMills.Floors` |
| `eq:gen-floor` at **every** level for `Sp(2)`: `min_{p+q=k} C₂ = k²/4 + k` and for `G₂`: `min_{p+q=k} C₂ = k²/3 + 5k/3`, attained at `(0,k)`, plus the `½ c_G k² + c_0 k` forms | `YangMills.FloorRank2` (`sp2_floor_all`, `g2_floor_all`, `sp2_floor_growth`, `g2_floor_growth`) |
| `eq:gen-floor` at every level for `Sp(3)`: `min_{p+q+s=k} C₂ = k²/4 + 3k/2`, and quadratic growth for `SO(7)` and `Sp(3)` | `YangMills.FloorRank3` (`sp3_floor_all`, `so7_floor_growth`, `sp3_floor_growth`) |
| `eq:gen-floor` at every level for `F₄`: `min_{p+q+s+t=k} C₂ = k²/2 + 11k/2`, and `eq:sn-floor` for `SU(4)`: `k²/8 + 3k/2 ≤ C₂` | `YangMills.FloorRank4` (`f4_floor_all`, `su4_floor_growth`, `su4_floor_sn`, `f4_floor_growth`) |
| the spin-`j` space: homogeneous binary forms of degree `j`, `V_j := MvPolynomial.homogeneousSubmodule (Fin 2) K j`, with membership `mem_spinSpace` | `YangMills.Spin` (`spinSpace`, `mem_spinSpace`) |
| `dim V_j = j + 1` (count of degree-`j` monomials in two variables) | `YangMills.Spin` (`spinSpace_finrank`, `degreeFin2Equiv`) |
| the `sl₂` triple on binary forms: `e = X 0 * pderiv 1`, `f = X 1 * pderiv 0`, `h = X 0 * pderiv 0 - X 1 * pderiv 1`, preserving each `V_j`, with `⁅e,f⁆ = h`, `⁅h,e⁆ = 2e`, `⁅h,f⁆ = -2f` | `YangMills.Spin` (`spinE`, `spinF`, `spinH`, `spinE_mem`, `spinF_mem`, `spinH_mem`, `spinE_comm_spinF`, `spinH_comm_spinE`, `spinH_comm_spinF`) |
| the highest-weight vector `X 0 ^ j` of `V_j`: `h`-eigenvalue `j`, killed by `e` | `YangMills.Spin` (`spinH_X0_pow`, `spinE_X0_pow`) |
| the Casimir `J² = (1/4)h² + (1/2)(ef+fe)` acts on `V_j` by `j(j+2)/4 = d(d+2)/4` (`d = 2j`) | `YangMills.Spin` (`spinCasimir`, `spinCasimir_apply`) |
| the weight string `f^i (X 0 ^ j) = (j.descFactorial i) • X 0 ^ (j-i) * X 1 ^ i` is a basis of `V_j` (irreducibility of the spin-`j` space with highest weight `j`) | `YangMills.Spin` (`spinWeight`, `spinWeight_eq`, `spinWeight_linearIndependent`, `spinWeight_span`, `spinWeightBasis`) |
| the cut as an honest subspace of `Fin n → ℝ`: `v ∈ cutSub lev L ↔ ∀ i, L < lev i → v i = 0`, invariant under the compressed matrix, and the existence of an eigenvector supported in the cut | `YangMills.CutSub` (`cutSub`, `mem_cutSub`, `cutSub_invariant`, `cutSub_exists_eigenvector`) |
| the diagonal `sl₂` action on a tensor square of binary forms (`e ⊗ 1 + 1 ⊗ e`, etc.) is again an `sl₂` triple; the highest-weight vector `X 0 ^ j ⊗ X 0 ^ k` has weight `j + k` and is killed by `E` | `YangMills.Tensor` (`tensorE`, `tensorF`, `tensorH`, `tensorE_comm_tensorF`, `tensorH_comm_tensorE`, `tensorH_comm_tensorF`, `tensorE_high`, `tensorH_high`) |
| Clebsch–Gordan, first step: the `sl₂`-equivariant injective map `V_{j+k} → V_j ⊗ V_k` sending `f^i (X 0 ^ (j+k))` to `f^i (X 0 ^ j ⊗ X 0 ^ k)` (left inverse: the multiplication map) | `YangMills.CG` (`cgMap`, `cgMap_spinWeight`, `cgMap_spinF`, `cgMap_spinH`, `cgMap_spinE`, `cgMap_injective`, `mulTensor_cgMap`) |
| the graded piece `V_j ⊗ V_k`: submodule `tensorPiece` with monomial basis `tensorMonomialBasis` and dimension `(j+1)(k+1)`, invariant under `tensorF`/`tensorE`, with `cgMap` landing in it | `YangMills.CGDecomp` (`tensorPiece`, `tensorMonomialBasis`, `tensorPiece_finrank`, `cgMap_mem_tensorPiece`) |
| the **second highest-weight vector** `nextHigh j k` (`j, k ≥ 1`): annihilated by `tensorE`, `tensorH`-eigenvector of weight `j+k−2`, nonzero in char 0, killed by `mulTensor`, and **not in the range of `cgMap`** | `YangMills.CGDecomp` (`nextHigh`, `tensorE_nextHigh`, `tensorH_nextHigh`, `nextHigh_ne_zero`, `mulTensor_nextHigh`, `nextHigh_not_mem_range`) |
| the multiplicity-free dimension count `(j+1)(k+1) = ∑_{r < min j k + 1} (j+k−2r+1)` and its `finrank` form | `YangMills.CGDecomp` (`tensorPiece_finrank_sum`, `tensorPiece_finrank_eq_sum`) |
| the **second Clebsch–Gordan summand**: the `tensorF`-string through `nextHigh` is an `sl₂`-submodule isomorphic to `V_{j+k−2}`; the `h`/`e`-action and nonzero string, plus the auxiliary `spinF`/`tensorF` facts (`spinF_pow_X0_pow_mul_X1_pow`, `spinF_pow_X0_pow_mul_X1_pow_eq_zero`, `spinF_pow_X0_pow_mul_X1`, `spinF_pow_X0_pow_mul_X1_eq_zero`, `tensorF_pow_tmul`, `tensorF_pow_nextHigh_eq_zero`) | `YangMills.CGSecond` (`tensorH_tensorF_pow_nextHigh`, `tensorE_tensorF_pow_nextHigh_succ`, `tensorF_pow_nextHigh_ne_zero`) |
| the second Clebsch–Gordan map `cgMap₂ : V_{j+k−2} → V_j ⊗ V_k` on the weight-string basis and highest-weight vector, `sl₂`-equivariant (`f`, `h`, `e`) | `YangMills.CGSecond` (`cgMap₂`, `cgMap₂_spinWeight`, `cgMap₂_high`, `cgMap₂_spinF`, `cgMap₂_spinH`, `cgMap₂_spinE`) |
| the string is linearly independent and `cgMap₂` is injective | `YangMills.CGSecond` (`linearIndependent_tensorF_nextHigh`, `cgMap₂_injective`) |
| `range (cgMap₂)` is disjoint from `range (cgMap)`; `mulTensor` on the string; `finrank = (j+k+1) + (j+k−1)` | `YangMills.CGSecond` (`mulTensor_tensorF_pow`, `mulTensor_cgMap₂`, `disjoint_range_cgMap_cgMap₂`, `finrank_range_sup`) |
| the **determinant vector** `detVec = X 0 ⊗ X 1 − X 1 ⊗ X 0`: killed by `tensorE`, `tensorH`, `tensorF` and `mulTensor`, nonzero in characteristic `0`, of bidegree `(1,1)` (`detVec ∈ tensorPiece j k ↔ j = 1 ∧ k = 1`) | `YangMills.CGDet` (`detVec`, `tensorE_detVec`, `tensorH_detVec`, `tensorF_detVec`, `mulTensor_detVec`, `detVec_ne_zero`, `detVec_mem_tensorPiece_one`, `detVec_mem_tensorPiece_iff`) |
| the **third highest-weight vector** `nextHigh₂ j k = D²(X 0^{j−2} ⊗ X 0^{k−2})` (`j, k ≥ 2`): annihilated by `tensorE`, weight `j+k−4`, nonzero in char 0, in `tensorPiece`, killed by `mulTensor`, and **not in `range (cgMap)`**; the `tensorF`-string through it (weights `j+k−4−2m`, the `tensorE`-action, nonzero vectors for `m ≤ j+k−4`) | `YangMills.CGDet` (`nextHigh₂`, `tensorE_nextHigh₂`, `tensorH_nextHigh₂`, `nextHigh₂_ne_zero`, `mulTensor_nextHigh₂`, `nextHigh₂_mem_tensorPiece`, `nextHigh₂_not_mem_range_cgMap`, `tensorH_tensorF_pow_nextHigh₂`, `tensorE_tensorF_pow_nextHigh₂_succ`, `tensorF_pow_nextHigh₂_ne_zero`) |
| weights on the graded piece and nilpotence: every `tensorH`-eigenvalue of a nonzero vector of `tensorPiece j k` is a monomial weight `2(a+b) − (j+k)`, so `|μ| ≤ j+k`; `tensorE^(j+k+1) = 0` and `tensorF^(j+k+1) = 0` on `tensorPiece j k` | `YangMills.PieceWeight` (`tensorH_eigenvalue_of_mem_tensorPiece`, `tensorH_eigenvalue_le`, `tensorE_pow_eq_zero_of_mem_tensorPiece`, `tensorF_pow_eq_zero_of_mem_tensorPiece`, `tensorE_pow_eq_zero_of_mem_tensorPiece'`) |
| the **highest-weight-vector theorem**: every nonzero `tensorE`-invariant subspace of `tensorPiece j k` contains a nonzero vector killed by `tensorE`; with `tensorF`-invariance as well, a `tensorH`-eigenvector of top weight | `YangMills.PieceWeight` (`exists_highest_weight_of_le`, `exists_top_weight_of_le`) |
| the halving point at the **upper (zero-gap) end** of the flow: with `μ` continuous on `[λ₀, λ_c]`, `μ(λ₀) > 0`, `λ₀ < λ_c` and `μ(λ)/√λ → 0` as `λ ↑ λ_c`, the range of `m` on `(λ₀, λ_c)` contains `(0, m(λ₀))`; the halving equation is solvable in `(λ₀, λ_c)`, uniquely under strict monotonicity, and the step and its iterates stay in `(0, λ_c)` | `YangMills.FlowUp` (`halvingMap_tendsto_zero_up`, `continuousOn_halvingMap_Icc`, `range_subset_up`, `exists_halving_point_up`, `halving_point_unique_up`, `existsUnique_halving_point_up`, `exists_halving_step_up`, `exists_halving_iterate_up`) |
| the **general determinant power** `detPow r = D^r`: killed by `tensorE` and `tensorH`, killed by `mulTensor` for `r > 0`, nonzero in characteristic `0`, in `tensorPiece r r`, with `detPow 0 = 1 ⊗ 1` and `detPow 1 = detVec` | `YangMills.CGGen` (`detPow`, `detPow_zero`, `detPow_one`, `tensorE_detPow`, `tensorH_detPow`, `mulTensor_detPow`, `detPow_ne_zero`, `detPow_mem_tensorPiece`) |
| the **general highest-weight vectors** `topVec j k r = D^r (X 0^{j−r} ⊗ X 0^{k−r})` for the whole range `r ≤ min j k`: annihilated by `tensorE`, `tensorH`-weight `j+k−2r`, nonzero in characteristic `0`, in `tensorPiece j k`, killed by `mulTensor` and not in `range (cgMap j k)` for `r > 0`; `topVec 0 = X 0^j ⊗ X 0^k`, `topVec 1 = nextHigh`, `topVec 2 = nextHigh₂` | `YangMills.CGGen` (`topVec`, `topVec_zero`, `topVec_one`, `topVec_two`, `tensorE_topVec`, `tensorH_topVec`, `topVec_ne_zero`, `mulTensor_topVec`, `topVec_mem_tensorPiece`, `topVec_not_mem_range_cgMap`) |
| the `tensorF`-string through `topVec` (`tensorH`-weights `j+k−2r−2m`) and the linear independence of the highest-weight family | `YangMills.CGGen` (`tensorH_tensorF_pow_topVec`, `linearIndependent_topVec`) |
| the **third Clebsch–Gordan summand**: `cgMap₃ : V_{j+k−4} → V_j ⊗ V_k` (`j, k ≥ 2`) through the `tensorF`-string of `nextHigh₂`, `sl₂`-equivariant, injective, `mulTensor` on the string, `range (cgMap₃)` disjoint from `range (cgMap)`, `finrank = (j+k+1) + (j+k−3)` | `YangMills.CGThird` (`tensorF_pow_nextHigh₂_eq_zero`, `cgMap₃`, `cgMap₃_spinWeight`, `cgMap₃_high`, `cgMap₃_spinF`, `cgMap₃_spinH`, `cgMap₃_spinE`, `linearIndependent_tensorF_nextHigh₂`, `cgMap₃_injective`, `mulTensor_cgMap₃`, `disjoint_range_cgMap_cgMap₃`, `finrank_range_sup₃`) |
| kernels: on the spin-`m` space `e` kills only multiples of `X 0^m`, `f` only multiples of `X 1^m`; the kernel of `tensorE` on `range (cgMap)` is the span of `X 0^j ⊗ X 0^k`, on `range (cgMap₂)` the span of `nextHigh`; `nextHigh` is not proportional to `nextHigh₂`; the kernel on the top two summands | `YangMills.KerE` (`spinE_eq_zero_iff`, `spinF_eq_zero_iff`, `ker_tensorE_range_cgMap`, `ker_tensorE_range_cgMap₂`, `nextHigh_not_proportional_nextHigh₂`, `ker_tensorE_range_cgMap_top_two`) |
| the `tensorF`-strings through `topVec j k r` and the **general Clebsch–Gordan map** `cgMapGen : V_{j+k−2r} → V_j ⊗ V_k` for every `r ≤ min j k` (weight-string basis `f^i (topVec j k r)`, `sl₂`-equivariant in `f`, `h`, `e`, injective; `mulTensor` kills the image for `r > 0`; recovers `cgMap` and `cgMap₂` at `r = 0, 1`; range disjoint from `range (cgMap)`) | `YangMills.CGStr` (`tensorE_tensorF_pow_topVec_succ`, `tensorF_pow_topVec_eq_zero`, `tensorF_pow_topVec_ne_zero`, `linearIndependent_tensorF_topVec`, `cgMapGen`, `cgMapGen_spinWeight`, `cgMapGen_high`, `cgMapGen_spinF`, `cgMapGen_spinH`, `cgMapGen_spinE`, `cgMapGen_injective`, `mulTensor_cgMapGen`, `cgMapGen_zero`, `cgMapGen_one`, `disjoint_range_cgMap_cgMapGen`) |
| the `tensorH`-weight spaces of the graded piece: `weightSpace K j k m`, the dimension inside `tensorPiece j k` as the number of monomial pairs `a + b = m`, the trapezoid count `min j m + 1 − (m − k)`, the sum `(j+1)(k+1)`, the top weight space of dimension `1`, and the multiplicity `r + 1` of the weight `j+k−2r` | `YangMills.WeightSpace` (`weightSpace`, `mem_weightSpace`, `finrank_weightSpace`, `card_weightPairs`, `sum_finrank_weightSpace`, `finrank_weightSpace_top`, `finrank_weightSpace_eq`) |
| each Clebsch–Gordan summand lies in the graded piece; the kernel of `tensorE` on the `r`-th summand is the line of `topVec j k r`; highest-weight vectors of distinct summands are not proportional; the summands `range (cgMapGen j k r)` are **pairwise disjoint** inside `V_j ⊗ V_k`; every `tensorH`-weight of the `r`-th summand is `j+k−2r−2i` (`i ≤ j+k−2r`) | `YangMills.CGKer` (`cgMapGen_mem_tensorPiece`, `ker_tensorE_range_cgMapGen`, `topVec_not_proportional`, `disjoint_range_cgMapGen`, `range_cgMapGen_le_weights`) |
| the weight projections of the graded piece: `weightProj K j k m` keeps the monomial basis pairs `a + b = m`, lands in the weight space, is idempotent, the projections sum to the identity, fixed points are the `tensorH`-eigenvectors of weight `2m − (j+k)`, the top-weight projection fixes `topVec j k r`, its rank is the monomial count, and it cuts the `tensorF`-strings (identity at `i = 0`, zero for `i > 0`) | `YangMills.WeightProj` (`weightProj`, `weightProj_apply_basis`, `tensorH_weightProj`, `weightProj_idem`, `sum_weightProj`, `weightProj_eq_self_of_eigen`, `eigen_of_weightProj_eq_self`, `weightProj_topVec`, `finrank_range_weightProj`, `weightProj_tensorF_pow_topVec`) |
| **completeness of the Clebsch–Gordan decomposition** `V_j ⊗ V_k = ⊕_{r ≤ min j k} V_{j+k−2r}`: a `tensorH`-eigenvector of another weight is killed by `weightProj`, the top-weight projection of the `r`-th summand kills the summands of smaller highest weight, the `r`-th summand meets the span of all summands above it trivially, the span of all summands has dimension `(j+1)(k+1)`, the graded piece is `⨆_r range (cgMapGen j k r)`, and the combined map `cgMapSum : (∀ r, V_{j+k−2r}) → V_j ⊗ V_k` is injective with range the graded piece | `YangMills.CGComplete` (`weightProj_eq_zero_of_eigen_of_ne`, `weightProj_cgMapGen_of_lt`, `disjoint_range_cgMapGen_iSup`, `finrank_iSup_range_cgMapGen`, `tensorPiece_eq_iSup_range_cgMapGen`, `cgMapSum`, `cgMapSum_apply`, `cgMapSum_injective`, `range_cgMapSum`) |
| the animals of the dressing (the carrier `Animal = Finset Plaquette`), their mod-2 boundary and toggle, additivity under symmetric difference, the toggle algebra, preservation of masks, the link bound `|∂γ| ≤ 4|γ|`, and the anchor count `k` single-plaquette toggles reach only animals of size `≤ k` (the λ-degree is at least the size) | `YangMills.Animals` (`Animal`, `animalMask`, `toggleAnimal`, `animalMask_symmDiff`, `toggleAnimal_involutive`, `animalMask_isMask`, `isMask_toggleAnimal`, `card_animalMask_le`, `steps_eq_toggleAnimal`) |
| the toggle algebra on the excitation space `Exc σ = σ → Bool`: `τ_γ` creates the excitation `γ` from the vacuum (a single matrix element), acts only on the support of `γ`, changes the support by `∆γ`, is an involution, and disjoint supports commute; the linear toggle operator `tauLin` maps the vacuum basis vector to the excited one and is its own inverse | `YangMills.ToggleAlgebra` (`Exc`, `tau`, `tau_vac`, `tau_vac_eq_iff`, `tau_apply_of_notMem`, `excSupport_tau`, `tau_involutive`, `tau_comm_of_disjoint`, `tauLin`, `tauLin_basis_vac`, `tauLin_mul_self`) |
| the dressing equation as a formal power series: the expansion of `e^{-D}He^{D}` in powers of `λ` (coefficient `H₀D_{n+1} − D_{n+1}H₀` plus a remainder in `D₁,…,Dₙ`) and the recursion for the coefficients `D_n` (`(H₀ − E₀)(D_{n+1}|0⟩) = E_{n+1}|0⟩ − Rₙ|0⟩`, `E_{n+1} = ℓ(Rₙ|0⟩)/ℓ(|0⟩)`, `Q(D_{n+1}|0⟩) = −G(Q(Rₙ|0⟩))`) | `YangMills.DressingSeries` (`hamSer`, `expSer`, `conjSer`, `expSer_coeff_zero`, `expSer_coeff_eq_of_coeff_eq`, `conjSer_coeff_zero`, `resTerm`, `conjSer_coeff_succ`, `resTerm_congr`, `DressingEq`, `recursion`, `recursion'`, `recursion_E`, `recursion_D`) |

`eq:gen-floor` and `eq:sn-floor` now hold at **all levels** for `Sp(2)`, `G₂`, `Sp(3)` and `F₄` (exact floors) and for `SO(7)`, `SU(4)` (explicit quadratic growth), `SU(3)` having already been done in `YangMills.SUn`; what remains of that statement family is the uniform-in-`n` `SU(n)` version and the uniform-in-`G` version, which need root-system theory.

## The layers that remain

**Stage 2 — the cut is an order (item (i)).**
*Done:* `YangMills.LevelCut` proves the combinatorial core: if `A` preserves
`lev` and `B` moves it by at most one, a nonzero coefficient of `λ^k` in
`(A + λB)^m` at the entry `(i, j)` forces `lev j ≤ lev i + k`, and
`coefMat_trunc` shows that compressing `A`, `B` to the levels `≤ L` leaves
the entry `(i, j)` of every `λ^k` coefficient, `k ≤ L`, unchanged whenever
`lev i + k ≤ L` (in particular from the vacuum).  `YangMills.Perturb` adds the
perturbative form: for a formal solution of the eigenvalue equation
`(A + λB) v(λ) = e(λ) v(λ)` with `A` diagonal and `e 0` separated from the
positive levels, `supp_vk` shows `v k` is supported on the levels `≤ k`, and
`series_agree` shows that two solutions whose `B`'s differ only off the cut
agree in `e k` and in `v k` on the levels `≤ L` for `k ≤ L`.
*Solved since (the perturbative branch, `YangMills.Growth` and
`YangMills.Branch`):* the series converges — `pert_bound` gives the Catalan
majorant `|v k i| ≤ Cat k (β/δ)^k`, `|e k| ≤ β Cat (k-1) (β/δ)^{k-1}` when the
levels are separated by `δ` and the rows of `B` are bounded by `β` in `ℓ¹`,
hence `|e k| ≤ β (4β/δ)^{k-1}` and `summable_pertE`, `summable_pertV` give
absolute convergence for `4β|λ| < δ`; the limits solve the eigenvalue equation
(`tsum_eigen_equation`), satisfy the Rayleigh identity, and are the *least*
eigenvalue of `A + λB` when `e₀ = a i₀` is the bottom of the diagonal
(`eigen_branch_is_least`), a *simple* one (`eigen_branch_simple`) with an
explicit gap `7δ/16` to the rest of the spectrum (`eigen_branch_gap`); the
cut's own branch has the same properties (`cut_branch_is_least`,
`cut_branch_simple`, `cut_branch_gap`), its coefficients agree with the model's
through order `L` with a bound uniform in `L` (`cut_bound_uniform`), and the
cut ground energies converge to the branch, `|E_L - E| ≤ 2β|λ| r^L/(1-r)`
(`cut_ground_converges`).  `branch_summary` collects these in one statement,
and `YangMills.Variational` adds the Rayleigh principle: `E(λ)` is the minimum
of the quadratic form of `A + λB` over all vectors (equality at `V(λ)`, and only
there up to scale: `rayleigh_eq_iff`), the
cut energy is the minimum of the *full* quadratic form over the cut subspace,
and `E` is `β`-Lipschitz in `λ`.  The gap is visible in the form itself:
`rayleigh_gap_form` shows `(7δ/16)‖w‖² ≤ ⟨w, (A + λB - E) w⟩` on the
orthocomplement of `V(λ)` (via the eigenbasis expansion `quadForm_eigenbasis`).
*Remaining:* the *geometric* part of Stage 2.  The Clebsch–Gordan
decomposition of the tensor square is now formalised **in full** by
`YangMills.CGComplete`: `V_j ⊗ V_k = ⨆_{r ≤ min j k} cgMapGen j k r (V_{j+k−2r})`
(`tensorPiece_eq_iSup_range_cgMapGen`), the summands are pairwise disjoint
(`disjoint_range_cgMapGen_iSup`), the total dimension is `(j+1)(k+1)`
(`finrank_iSup_range_cgMapGen`), and the combined map
`cgMapSum : (∀ r, V_{j+k−2r}) → V_j ⊗ V_k` is injective with range the graded
piece (`cgMapSum_injective`, `range_cgMapSum`), so
`V_j ⊗ V_k ≅ ⊕_{r ≤ min j k} V_{j+k−2r}`; the weight projections
(`weightProj_eq_zero_of_eigen_of_ne`, `weightProj_cgMapGen_of_lt`) supply the
independence of the summands.  What remains of Stage 2 is the *geometric*
part: the spin networks on the block with loops `≤ L` and the level function,
the operator `K^{(L)}(λ)` as a real symmetric matrix on that space, and the
transport of the `lev`-graded model (its diagonal `a` and level-raising `B`).
Then `pertE_cut` reads: for `k ≤ L` the coefficient of `λ^k` in the ground
energy of the cut equals that of the exact model.

**Stage 3 — the flow (item (iii)).**
`m(λ) = 2 μ(λ)/√λ`, the halving map, and the existence/uniqueness of `λ'`
given the derivative bounds. Both ends of the flow are now formalised:
`YangMills.Flow` gives the halving point at the `λ → 0⁺` (strong-coupling) end
of `(0, λ₀]` given continuity there and `μ(λ)/√λ → 0` at `0⁺`, and
`YangMills.FlowUp` gives the upper (zero-gap) end on `(λ₀, λ_c)`: with `μ`
continuous on `[λ₀, λ_c]`, `μ(λ₀) > 0`, `λ₀ < λ_c` and the limit `m → 0` at
`λ ↑ λ_c`, the range of `m` on `(λ₀, λ_c)` contains `(0, m(λ₀))`
(`range_subset_up`), the halving equation is solvable in `(λ₀, λ_c)`
(`exists_halving_point_up`), uniquely under strict monotonicity
(`existsUnique_halving_point_up`), and the step and its iterates stay in
`(0, λ_c)` (`exists_halving_step_up`, `exists_halving_iterate_up`). What
remains are the derivative/monotonicity inputs and the weak-coupling premise
itself (the limit at `λ ↑ λ_c`); the derivative bounds come from the secondary
dressing transformation and are analytic inputs (Stage 4).

**Stage 4 — the dressing expansion and its convergence criterion (item (ii)).**
The anchor initial case is started, and the toggle algebra is now formalised
alongside `Animals`: `YangMills.Animals` supplies the carrier
(the animal as a finite set of plaquettes), the mod-2 boundary, the toggle
algebra, the preservation of masks, the link bound `|∂γ| ≤ 4|γ|`, and the count
`steps_eq_toggleAnimal` (the λ-degree of an animal is at least its size);
`YangMills.ToggleAlgebra` supplies the excitation space `Exc σ = σ → Bool`, the
operator `τ_γ` creating the excitation `γ` from the vacuum (a single matrix
element), pinned on its support (`tau_apply_of_notMem`), changing the support by
`∆γ` (`excSupport_tau`), an involution whose disjoint supports commute
(`tau_comm_of_disjoint`), together with its linear form `tauLin`.
`YangMills.DressingSeries` supplies the dressing equation as a formal power
series in `λ` for `H = H₀ + λH₁`: the coefficientwise exponential `expSer` of a
zero-constant-term series and the conjugation `conjSer D X = e^{-D} X e^{D}`
have zero constant term (`expSer_coeff_zero`, `conjSer_coeff_zero`), the
order-`n` coefficient of `expSer` depends only on `D₁,…,Dₙ`
(`expSer_coeff_eq_of_coeff_eq`), the coefficient of `λ^{n+1}` in
`conjSer D H` is `H₀ D_{n+1} − D_{n+1} H₀` plus a remainder `resTerm` depending
on `D₁,…,Dₙ` only (`conjSer_coeff_succ`, `resTerm_congr`), and the dressing
equation `DressingEq` implies the recursion at order `n+1`,
`(H₀ − E₀)(D_{n+1}|0⟩) = E_{n+1}|0⟩ − Rₙ|0⟩` (`recursion`, `recursion'`),
whose stretched solves are `E_{n+1} = ℓ(Rₙ|0⟩)/ℓ(|0⟩)` (`recursion_E`) and
`Q(D_{n+1}|0⟩) = −G(Q(Rₙ|0⟩))` (`recursion_D`).
Still to be done: the amplitudes `t_γ`, the two generations, the
convergence criterion `2 γ₀ η < 1`, and the identification of the sum with the
resolvent of `K`.

**Stage 5 — the continuum limit (item (iv)).**
Needs infinite-volume limits of lattice models and a notion of the continuum
`2+1`-dimensional gauge theory. There is no such definition in Mathlib.

## Status

Stages 0–1 are in the repository. Stages 2–5 are not: the formal statement of
Theorem 11.1 as a whole is not yet written, and the analytic content of the
paper is at present carried by the text alone. The Lean code covers the finite
statements listed in the table of §11 ("Machine verification") of the paper.
