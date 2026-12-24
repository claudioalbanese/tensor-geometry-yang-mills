# Roadmap: formalising Theorem 11.1

Theorem 11.1 of `paper/tensor-geometry-yang-mills.tex` has four items:
(i) the grading (the level-`L` cut is exact order by order),
(ii) the mass gap (the doubly graded dressing expansion converges),
(iii) the flow (the halving map `m(λ') = m(λ)/2`),
(iv) the continuum limit.

This file records what is formalised, what is not, and the order in which the
rest can be done.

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
*Remaining:* the *geometric* cut space.  The first pieces are now built:
`YangMills.CutSub` provides the cut as an honest finite-dimensional subspace of
`Fin n → ℝ` (`cutSub`, `mem_cutSub`), invariant under the compressed matrix
`P B P` (`cutSub_invariant`), together with the existence of an eigenvector of
a symmetric compressed operator supported in the cut
(`cutSub_exists_eigenvector`), the Rayleigh infimum inside the cut being
attained.  `YangMills.Spin` provides the spin-`j` space `V_j` of binary forms of degree `j`, of
dimension `j+1`, and the `sl₂` triple `spinE`, `spinF`, `spinH` acting on it
(preserving every `V_j`, with the standard commutators).  The quadratic Casimir
`J² = (1/4) h² + (1/2)(ef + fe)` acts on `V_j` by `j(j+2)/4 = d(d+2)/4`
(`d = 2j`), so the electric term `a` of the model is the Casimir on `V_j`; the
highest-weight vector `X 0 ^ j` is an `h`-eigenvector with eigenvalue `j` killed
by `e`, and the weight strings `f^i (X 0 ^ j)` (`0 ≤ i ≤ j`, with
`f^i (X 0 ^ j) = (j.descFactorial i) • X 0 ^ (j-i) * X 1 ^ i`) are linearly
independent and span `V_j`, so `V_j` is irreducible with highest weight `j`
(`spinWeight`, `spinWeight_linearIndependent`, `spinWeight_span`,
`spinWeightBasis`).  `YangMills.Tensor` builds the diagonal `sl₂` action on a tensor square
(`e ⊗ 1 + 1 ⊗ e`, etc.), again an `sl₂` triple, with highest-weight vector
`X 0 ^ j ⊗ X 0 ^ k` of weight `j + k`.  `YangMills.CG` builds the top
irreducible of the tensor square: the Clebsch–Gordan map `cgMap` sending
`f^i (X 0 ^ (j+k))` to `f^i (X 0 ^ j ⊗ X 0 ^ k)` is `sl₂`-equivariant (`f`, `h`
and `e`: `cgMap_spinF`, `cgMap_spinH`, `cgMap_spinE`) and injective
(`cgMap_injective`), with the multiplication of polynomials `mulTensor` as left
inverse (`mulTensor_cgMap`).  `YangMills.CGDecomp` continues this: the graded
piece `V_j ⊗ V_k` is realised as the submodule `tensorPiece` with monomial
basis `tensorMonomialBasis` and dimension `tensorPiece_finrank`
(`(j+1)(k+1)`), invariant under `tensorF` and `tensorE`, with `cgMap` landing in
it (`cgMap_mem_tensorPiece`); the second highest-weight vector `nextHigh j k` is
annihilated by `tensorE` and has weight `j+k−2` (`tensorE_nextHigh`,
`tensorH_nextHigh`), is nonzero in characteristic `0` (`nextHigh_ne_zero`), is
killed by `mulTensor` (`mulTensor_nextHigh`), and is **not** in the range of
`cgMap` (`nextHigh_not_mem_range`), so `range (cgMap j k)` is a proper subspace
of the graded piece; and the multiplicity-free dimension count
`tensorPiece_finrank_sum` / `tensorPiece_finrank_eq_sum` reads
`(j+1)(k+1) = ∑_{r < min j k + 1} (j+k−2r+1)`.  `YangMills.CGSecond` adds
the second summand: the `tensorF`-string through `nextHigh` is an `sl₂`-submodule
isomorphic to `V_{j+k−2}` — `cgMap₂ : V_{j+k−2} → V_j ⊗ V_k` is `sl₂`-equivariant
(`cgMap₂_spinF`, `cgMap₂_spinH`, `cgMap₂_spinE`), the string is linearly
independent (`linearIndependent_tensorF_nextHigh`), so `cgMap₂` is injective
(`cgMap₂_injective`), and `range (cgMap₂)` is disjoint from `range (cgMap)`
(`disjoint_range_cgMap_cgMap₂`), with `finrank_range_sup` giving dimension
`(j+k+1) + (j+k−1)`.  Two summands `V_{j+k} ⊕ V_{j+k−2}` of the tensor square
are therefore formalised.  `YangMills.CGDet` adds the **third highest-weight
vector** `nextHigh₂ j k = D²(X 0^{j−2} ⊗ X 0^{k−2})` (`j, k ≥ 2`), of weight
`j+k−4`, annihilated by `tensorE`, in `tensorPiece` and **not** in
`range (cgMap)` (`nextHigh₂_not_mem_range_cgMap`), together with the
`tensorF`-string through it (weights `j+k−4−2m`, the `tensorE`-action, and
nonzero vectors up to `m ≤ j+k−4`), and the determinant vector
`detVec = X 0 ⊗ X 1 − X 1 ⊗ X 0`, killed by `tensorE`, `tensorH`, `tensorF` and
`mulTensor`, nonzero in characteristic `0` (`detVec_ne_zero`) and of bidegree
`(1,1)` only (`detVec_mem_tensorPiece_iff`).  `YangMills.PieceWeight` adds the
weights of `tensorH` on the graded piece (`tensorH_eigenvalue_of_mem_tensorPiece`,
`tensorH_eigenvalue_le`: every eigenvalue is a monomial weight
`2(a+b) − (j+k)`, so `|μ| ≤ j+k`), the nilpotence of the raising and lowering
operators on it (`tensorE_pow_eq_zero_of_mem_tensorPiece`,
`tensorF_pow_eq_zero_of_mem_tensorPiece`: `e^{j+k+1} = f^{j+k+1} = 0` on
`tensorPiece j k`), and the **highest-weight-vector theorem**
(`exists_highest_weight_of_le`): every nonzero `tensorE`-invariant subspace of
`tensorPiece j k` contains a nonzero vector killed by `tensorE`, and with
`tensorF`-invariance as well a `tensorH`-eigenvector of top weight
(`exists_top_weight_of_le`) — a structural fact towards the completeness of
the decomposition.  `YangMills.CGGen` generalises the two highest-weight
vectors to the whole family `topVec j k r = D^r (X 0^{j−r} ⊗ X 0^{k−r})`
(`r ≤ min j k`) built from the powers `detPow r` of the determinant vector:
`tensorE_topVec` (`e` kills every one of them), `tensorH_topVec` (weight
`j + k - 2r`), `topVec_ne_zero`, `mulTensor_topVec`, `topVec_mem_tensorPiece`,
`topVec_not_mem_range_cgMap`, the string weights `tensorH_tensorF_pow_topVec`,
and their linear independence (`linearIndependent_topVec`).
`YangMills.CGThird` adds the third summand `cgMap₃ : V_{j+k−4} → V_j ⊗ V_k`
(`j, k ≥ 2`), equivariant in `f`, `h`, `e` and injective, with
`disjoint_range_cgMap_cgMap₃` and the dimension count `finrank_range_sup₃`
(`(j+k+1) + (j+k−3)`).  `YangMills.KerE` identifies the highest-weight vectors
as kernels: `spinE_eq_zero_iff` and `spinF_eq_zero_iff` on `spinSpace K m`,
`ker_tensorE_range_cgMap` and `ker_tensorE_range_cgMap₂` on the two summands,
and `nextHigh_not_proportional_nextHigh₂`.  `YangMills.CGStr` builds the general
Clebsch–Gordan map `cgMapGen : V_{j+k−2r} → V_j ⊗ V_k` for every `r ≤ min j k`
(on the weight-string basis, sending `f^i (X 0 ^ (j+k−2r))` to
`f^i (topVec j k r)`): `sl₂`-equivariant in `f`, `h`, `e`
(`cgMapGen_spinF`, `cgMapGen_spinH`, `cgMapGen_spinE`), injective
(`cgMapGen_injective`), with the string linearly independent
(`linearIndependent_tensorF_topVec`), `mulTensor` killing the image for `r > 0`
(`mulTensor_cgMapGen`), recovering `cgMap` and `cgMap₂` at `r = 0, 1`
(`cgMapGen_zero`, `cgMapGen_one`) and disjoint range
(`disjoint_range_cgMap_cgMapGen`).  `YangMills.WeightSpace` computes the
`tensorH`-weight spaces of the graded piece: the dimension of
`weightSpace K j k m ⊓ tensorPiece j k` is the number of monomial pairs
`a + b = m` (`finrank_weightSpace`), the trapezoid count
`min j m + 1 − (m − k)` (`card_weightPairs`), summing to `(j+1)(k+1)`
(`sum_finrank_weightSpace`), the top weight space is `1`-dimensional
(`finrank_weightSpace_top`), and the weight `j+k−2r` has multiplicity `r + 1`
(`finrank_weightSpace_eq`).  `YangMills.CGKer` shows that the general
summands are **pairwise disjoint**: each `range (cgMapGen j k r)` lies in
`tensorPiece j k` (`cgMapGen_mem_tensorPiece`), the kernel of `tensorE` on the
`r`-th summand is the line of `topVec j k r` (`ker_tensorE_range_cgMapGen`),
the highest-weight vectors of distinct summands are not proportional
(`topVec_not_proportional`), every `tensorH`-weight of the `r`-th summand is
at most `j+k−2r` (`range_cgMapGen_le_weights`), and `disjoint_range_cgMapGen`
gives `range (cgMapGen j k r) ⊓ range (cgMapGen j k s) = ⊥` for `r ≠ s`;
since each `cgMapGen` is injective (`cgMapGen_injective`),
`∑_r V_{j+k−2r} ⊆ V_j ⊗ V_k` is a direct sum.  `YangMills.WeightProj`
formalises the weight projections of the graded piece: `weightProj K j k m`
keeps the monomial basis pairs `a + b = m` (`weightProj_apply_basis`), lands
in the weight space (`tensorH_weightProj`), is idempotent (`weightProj_idem`),
the projections sum to the identity (`sum_weightProj`), a vector is fixed
exactly when it is a `tensorH`-eigenvector of weight `2m − (j+k)`
(`weightProj_eq_self_of_eigen`, `eigen_of_weightProj_eq_self`), the top-weight
projection fixes `topVec j k r` (`weightProj_topVec`) and cuts the
`tensorF`-strings (`weightProj_tensorF_pow_topVec`: the identity at `i = 0`
and `0` for `i > 0`), and the rank of `weightProj` is the monomial count
(`finrank_range_weightProj`).  What is formalised is still a model with a
combinatorial index set `Fin n` and a level function `lev`; what remains for
the completeness of `V_j ⊗ V_k = ⊕_r V_{j+k−2r}` is the dimension count
`∑_r (j+k−2r+1) = (j+1)(k+1)` assembled into
`tensorPiece j k = ⨆_r range (cgMapGen j k r)`; further remain the spin
networks on the block with loops `≤ L`, the operator `K^{(L)}(λ)` as a real
symmetric matrix on that space, and the transport of the `lev`-graded model
to that space (its diagonal `a` and level-raising `B`).  Then `pertE_cut`
reads: for `k ≤ L` the coefficient of `λ^k` in the ground energy of the cut
equals that of the exact model.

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
Needs a formal theory of animals, decorated contours and the sum over them,
the bound `2 γ₀ η < 1`, and the identification of the sum with the resolvent
of `K`. Nothing of this is formalised.

**Stage 5 — the continuum limit (item (iv)).**
Needs infinite-volume limits of lattice models and a notion of the continuum
`2+1`-dimensional gauge theory. There is no such definition in Mathlib.

## Status

Stages 0–1 are in the repository. Stages 2–5 are not: the formal statement of
Theorem 11.1 as a whole is not yet written, and the analytic content of the
paper is at present carried by the text alone. The Lean code covers the finite
statements listed in the table of §11 ("Machine verification") of the paper.
