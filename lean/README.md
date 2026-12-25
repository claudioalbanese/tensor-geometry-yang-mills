# `YangMills`: Lean companion of *The mass of Yang–Mills*

Formalisation of every Definition, Lemma, Theorem and Corollary of the
article `mass-of-yang-mills.tex`, and of the finite and algebraic statements
of the main theorem of `tensor-geometry-yang-mills.tex`
(§“The main theorem”, Theorem 11.1).  Toolchain `leanprover/lean4:v4.34.1`,
Mathlib pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612` (the revision of
`archive/lean`).

Build:

```
lake exe cache get      # once
lake build              # library YangMills
lake env lean YangMills/Audit.lean    # axiom audit
```

## Module map

| module | article item | declaration |
|---|---|---|
| `YangMills.Basic` | Def. 2.1 (torus, links, plaquettes) | `Torus`, `Link`, `Plaquette`, `linkTarget`, `linkEnds`, `plaqLinks` |
| | Def. 2.2 (incidence, mask) | `incident`, `incidence`, `IsMask` |
| | Def. 2.3 (toggle) | `toggle` |
| | Lemma 2.4 (`∂P` is a mask) | `plaqLinks_isMask` |
| | Lemma 2.5 (masks closed under `△`) | `even_incidence_symmDiff` |
| | Cor. 2.6 (toggle preserves masks) | `isMask_toggle` |
| `YangMills.Sectors` | Def. 2.7 (cuts, parity characters) | `cutX`, `cutY`, `parity` |
| | Lemma 2.8 (toggle invariance) | `parity_cutX_toggle`, `parity_cutY_toggle` |
| `YangMills.Toggle` | Def. 2.9 (toggle sign) | `toggleSign` |
| | Def. 2.10 (sign gauge) | `signGauge` |
| | Thm. 2.11 (sign gauge identity) | `signGauge_plaq_toggle`, `signGauge_plaq_toggleSign` |
| | Lemma (four links) | `plaqLinks_card` |
| `YangMills.Dressing` | Def. 2.12 (block data, Riccati map, graph) | `blockH`, `riccati`, `graphVec` |
| | Thm. 2.13 (invariant graph) | `invariant_graph` |
| `YangMills.Clock` | Def. 2.14 (clock operator) | `clockOp` |
| | Def. 2.15 (clock angles, vectors) | `clockAngle`, `clockVec` |
| | Thm. 2.16 (clock eigenvectors) | `clock_eigenvector` |
| | Thm. 2.17 (distinct eigenvalues) | `clock_eigenvalues_distinct` |
| | Def. 2.18 (clock gap) | `clockGap` |
| | Thm. 2.19 (clock gap positive) | `clockGap_pos` |
| `YangMills.CombesThomas` | Lemma (Combes--Thomas), Sec. 3.11 | `combes_thomas` |
| | finite-dimensional helpers | `matCLM`, `diagCLM`, `resolvent_perturb`, `delta_norm_bound` |
| `YangMills.Audit` | axiom audit | `#print axioms` |

## `tensor-geometry-yang-mills.tex`: the grading and the `SU(n)` Casimir

| module | statement of the note | declaration |
|---|---|---|
| `YangMills.Animals` | the animal of the dressing: a finite set of plaquettes, its mod-2 boundary and the toggle `m ↦ m ∆ ∂γ` | `Animal`, `animalInc`, `animalMask`, `toggleAnimal` |
| | the boundary of a singleton is the plaquette boundary; the toggle of a singleton is the plaquette toggle | `animalMask_singleton`, `toggleAnimal_singleton` |
| | the boundary is additive under symmetric difference (and the union of disjoint animals) | `animalMask_symmDiff`, `animalMask_union`, `animalInc_union` |
| | the toggle algebra: composition, involutivity, commutativity | `toggleAnimal_symmDiff_comp`, `toggleAnimal_comp`, `toggleAnimal_involutive`, `toggleAnimal_comm` |
| | the boundary of an animal is a mask, and toggling by an animal preserves masks | `animalMask_isMask`, `isMask_toggleAnimal` |
| | the boundary of an animal of size `k` has at most `4k` links | `card_animalMask_le` |
| | the anchor count: `k` single-plaquette toggles reach the toggle of an animal of size `≤ k` (the λ-degree is at least the size) | `steps_eq_toggleAnimal` |
| | animals of size `1` are the singletons | `card_eq_one_iff` || `YangMills.ToggleAlgebra` | the excitation space `Exc σ = σ → Bool`, the toggle `τ_γ` flipping the plaquettes of `γ`, the vacuum `vac`, the state `ind γ` and the support `excSupport` | `Exc`, `vac`, `excSupport`, `toggleAt`, `tau`, `ind` |
| | `τ_γ` creates the excitation `γ` from the vacuum (`tau_vac`) and `γ ↦ τ_γ vac` is injective; a single toggle is `τ_{s}` and `τ_γ τ_{γ'} = τ_{γ ∆ γ'}` | `tau_vac`, `tau_vac_eq_iff`, `ind_injective`, `toggleAt_eq_tau`, `tau_comp` |
| | disjoint supports add and commute; each toggle is an involution, acts only on the support of `γ`, and changes the support by symmetric difference with `γ` | `tau_union_of_disjoint`, `tau_involutive`, `toggleAt_involutive`, `tau_apply_of_notMem`, `excSupport_tau`, `tau_comm_of_disjoint` |
| | the linear toggle operator on `Exc σ → ℝ` (basis permutation by `τ_γ`): its action, its value on the vacuum basis vector, commutation on disjoint supports, and `(tauLin γ) ∘ (tauLin γ) = id` | `tauLin`, `tauLin_apply`, `tauLin_basis_vac`, `tauLin_comm_of_disjoint`, `tauLin_mul_self` || `YangMills.Grading` | one step of `B'` moves a link by one column (eq. 47, 53) | `Step` |
| | `N`-fold reachability | `Reach`, `reach_trans` |
| | reachability bound: `b ≤ a + N` | `reach_le` |
| | from the vacuum: `N` steps reach level `≤ N` | `reach_zero_le`, `reach_zero_le_of_le` |
| `YangMills.SUn` | row lengths from the Dynkin labels | `rowLen` |
| | the level `d(λ) = ∑ pᵢ` (eq. 53) | `level`, `boxes`, `casimir2` |
| | `d(λ) = ℓ₁` (the number of columns) | `level_eq_firstRow` |
| | `SU(2)`: `C₂ = d(d+2)/4` | `casimir2_sl2` |
| | the arithmetic price `(2k+1)/8` (eq. 49) | `Aelec`, `su2_ramp`, `su2_ramp_sum` |
| | `SU(3)`: `C₂ = (p²+q²+pq)/3 + p + q` | `casimir2_su3` |
| | `C₂(3) = C₂(3̄) = 4/3`, `C₂(8) = 3`, `C₂(6) = 10/3` | `su3_casimir_values` |
| | not monotone: `C₂(3) = C₂(3̄)`, `C₂(6) > C₂(8)` | `su3_not_monotone` |
| | `SU(3)` floor at level `2t`: `t² + 2t` | `su3_floor_even` |
| | `SU(3)` floor at level `2t+1`: `(3k²+1)/12 + k` | `su3_floor_odd` |
| | `SU(4)` closed form | `casimir2_su4_form` |
| | `SU(4)` floor at `k = 1,2,3,4`: `15/8, 4, 55/8, 10` (eq. 55) | `su4_floor_one` … `su4_floor_four` |
| `YangMills.Simple` | the step lemma for a compact simple group: `d(λ') ≤ d(λ) + d(μ)` (eq. 56) | `step_le` |
| | the cut is finite: finitely many weights with `∑ sᵢ pᵢ ≤ M`, `sᵢ > 0` | `finite_level_set` |
| | the count is at most `∏ᵢ (⌊M/sᵢ⌋ + 1)` | `card_level_set_le` |
| | the count of the unit-weight level set `{∑ p ≤ N}` is at most `binom(N + r, r)` | `card_level_le_choose` |
| | the count of `{∑ sᵢ pᵢ ≤ M}` is at most `binom(⌊M/s₀⌋ + r, r)`, `sᵢ ≥ s₀ > 0` | `card_level_choose` |
| | `G₂`: `C₂(p,q) = p² + pq + q²/3 + 3p + 5q/3` | `c2G2` |
| | `C₂(14) = 4 = h∨`, `C₂(7) = 2` | `g2_casimir` |
| | `G₂` floor at `k = 1,2,3,4`: `2, 14/3, 8, 12` (eq. 58) | `g2_floor_one` … `g2_floor_four` |
| `YangMills.Circuits` | Cayley–Hamilton for `2 × 2`: `A (tr A · 1 − A) = det A • 1` | `mul_trace_sub_self` |
| | closure: `tr(AB) + tr(A(tr B · 1 − B)) = tr A · tr B` | `trace_mul_add_trace_mul_inv` |
| `YangMills.LevelCut` | the coefficient of `λ^k` in `(A + λB)^m` | `coefMat` |
| | `(A + λB)^m = ∑_k λ^k • coefMat A B m k` | `sum_coefMat` |
| | the same identity holds through `λ^L` on the cut, from the vacuum | `sum_coefMat_trunc` |
| | a nonzero `λ^k` coefficient connects only level `≤ k` (eq. 60) | `coefMat_level_le` |
| | the cut at level `L` leaves every `λ^k` coefficient, `k ≤ L`, unchanged | `coefMat_trunc` |
| | the compression `P B P` still raises the level by ≤ 1 and is `B` on the cut | `cut_spec` |
| | with a sign grading (`A` preserves, `B` flips) only the parity-matching entries survive | `coefMat_parity` |
| | odd coefficients of diagonal entries vanish (the series is even, as at `SU(2)`) | `coefMat_diag_odd_zero` |
| | odd coefficients have zero trace | `trace_coefMat_odd_zero` |
| `YangMills.Perturb` | the perturbative level bound: `v k` lives on levels `≤ k` | `supp_vk` |
| | the cut reproduces `e k` and `v k` on the levels `≤ L` for `k ≤ L` | `series_agree` |
| | the formal solution is unique (same data, same normalisation) | `series_unique` |
| | the formal solution exists and solves the recursion | `pertState`, `pertV`, `pertE`, `pert_rec` |
| | the cut computes the eigenvalue coefficients through `λ^L` | `pertE_cut` |
| | `e₁ = B_{i₀i₀}`, `v₁(i) = -B_{i i₀}/(a_i - e₀)` | `pertE_one`, `pertV_one` |
| | `e₂ = -∑_{x≠i₀} B_{i₀x}B_{x i₀}/(a_x - e₀)` | `pertE_two` |
| | the coefficients are homogeneous in `B`: `B ↦ cB` scales `e k`, `v k` by `c^k` | `pert_scale`, `pertE_smul_zero`, `pertV_smul_zero` |
| | the equation `(A + λB)v = ev` holds at every order `k ≥ 1` | `pert_order` |
| | with a sign grading (`B` flips the sign) `v k` sits on the sign `(-1)^k s i₀` and `e k = 0` at odd `k` | `pert_sign_grading` |
| `YangMills.Growth` | the eigenvalue recurrence collapses: `e (k+1) = ∑ x, B i₀ x * v k x` | `pertE_step` |
| | the Catalan recursion, split at its ends and reindexed | `catalan_split`, `catalan_Icc`, `sum_Icc_one_eq_sum_range` |
| | the Catalan majorant: `|v k i| ≤ Cat k · (β/δ)^k`, `|e k| ≤ β · Cat (k-1) · (β/δ)^{k-1}` | `pert_bound` |
| | `Cat k ≤ 4^k` | `catalan_le_four_pow` |
| | geometric form: `|e k| ≤ β (4β/δ)^{k-1}`, `|v k i| ≤ (4β/δ)^k` | `pertE_bound_geom`, `pertV_bound_geom` |
| | both series `∑ e k λ^k`, `∑ v k i λ^k` converge for `4 β |λ| < δ` | `summable_pertE`, `summable_pertV` |
| | the limits `E(λ) = ∑ e k λ^k`, `V i(λ) = ∑ v k i λ^k` solve the eigenvalue equation `E V i = a i V i + λ ∑ x, B i x V x` | `tsum_eigen_equation` |
| | the Rayleigh identity `E ∑ V i² = ∑ a i V i² + λ ∑ i ∑ x, B i x V i V x`, and the quotient form of `E` | `tsum_eigen_rayleigh`, `tsum_eigen_rayleigh_div` |
| | level repulsion: symmetric vacuum row and `a x > e₀` give `e₂ ≤ 0`, with equality iff `B i₀ x = 0` off `i₀` | `pertE_two_nonpos` |
| | quadratic-form bound: symmetric `B` with row `ℓ¹` norms `≤ β` gives `|Vᵀ B V| ≤ β ‖V‖²` | `quad_form_bound` |
| | spectral location: `α ≤ a i ≤ α'` and `4 β |λ| < δ` give `E ∈ [α - |λ|β, α' + |λ|β]` | `tsum_eigen_mem` |
| | the limiting eigenvector is nonzero: `|V i₀| ≥ 1/2` for `16 β |λ| ≤ δ`, hence `∑ V i² ≠ 0`; the location estimate without further hypotheses | `pertV_vacuum_ge`, `pertV_norm_ne`, `tsum_eigen_mem'` |
| `YangMills.Branch` | the energy of a normalised eigenpair: `|e - e₀| ≤ |λ| β t` when `|v i| ≤ t` | `eigen_energy_le` |
| | normalisation: `|e - e₀| ≤ δ/2` and `4β|λ| < δ` give `|v i| ≤ 1` | `eigen_vec_le` |
| | uniqueness of the normalised eigenpair with `|e - e₀| ≤ δ/2` for `8β|λ| < δ` | `eigen_unique` |
| | the series eigenpair is the branch: `|E(λ) - e₀| ≤ δ/2` for `16β|λ| ≤ δ`, and the normalised series eigenpair is the only normalised eigenpair with `|e' - e₀| ≤ δ/2` | `pertE_near`, `eigen_unique_series` |
| | `|E(λ) - e₀| ≤ |λ|β` (the normalised series eigenvector has `|W i| ≤ 1`) | `pertE_close` |
| | the branch is the lowest eigenvalue: if `e₀ = a i₀` is the bottom of the diagonal then `E(λ)` is `≤` the energy of every nonzero eigenvector of `A + λB` | `eigen_branch_is_least` |
| | at a maximiser of `|v|` the energy is within `|λ|β` of the diagonal value; normalising an eigenvector at `i₀` | `eigen_at_max`, `normalise_eigen` |
| | compression lowers the row `ℓ¹` norms and preserves symmetry; the branch of the cut `A + λ P_L B P_L` is the least eigenvalue of the cut matrix; the cut's `k`-th coefficient equals the model's with the bound `β (4β/δ)^{k-1}`, uniformly in `L` | `compress_row_le`, `compress_symm`, `cut_branch_is_least`, `cut_bound_uniform` |
| | the ground energy of the branch is simple: any two nonzero eigenvectors with the series eigenvalue are proportional; an eigenpair with `|e' - e₀| ≤ δ/2` has `v' i₀ ≠ 0` | `eigen_branch_simple`, `eigen_vacuum_ne` |
| | quantitative gap at the branch: a nonzero eigenvector not proportional to the branch has energy `≥ E(λ) + 7δ/16` (same for the cut matrix) | `eigen_branch_gap`, `cut_branch_gap`, `cut_branch_simple` |
| | the cut ground energies converge to the branch: `|E_L(λ) - E(λ)| ≤ 2β|λ| r^L/(1 - r)`, `r = 4β|λ|/δ` | `cut_ground_converges` |
| | item (i) at the branch in one statement: the series solve `(A + λB) V = E V`, `E` is least, the branch is simple, `E_L → E` | `branch_summary` |
| `YangMills.Variational` | the matrix `A + λB` as a real Hermitian matrix; its matrix-vector product and quadratic form | `branchMat`, `branchMat_mulVec`, `branchMat_quad`, `branchMat_isHermitian` |
| | the Rayleigh principle at the branch: `E(λ) ‖v‖² ≤ ∑ a i (v i)² + λ ∑∑ B i x v i v x` for **every** `v` (via `N = M - E` positive semidefinite) | `rayleigh_min` |
| | quotient form `E(λ) ≤ q(v)/‖v‖²` for `v ≠ 0`, and equality at the series vector `V(λ)` | `rayleigh_min_div`, `rayleigh_attained` |
| | the cut energy is the minimum of the *full* quadratic form over the vectors supported on the levels `≤ L` | `cut_rayleigh_min` |
| | `E` is Lipschitz in `λ`: `|E(λ) - E(λ')| ≤ β |λ - λ'|` | `branch_energy_lipschitz` |
| | the kernel of a PSD matrix: a vanishing quadratic form forces `N *ᵥ v = 0`; `A + λB - E(λ)` is PSD | `mulVec_eq_zero_of_posSemidef`, `branchMat_sub_posSemidef` |
| | equality in the variational bound holds **exactly** at the multiples of `V(λ)`: the minimiser is the branch | `rayleigh_eq_iff` |
| | testing against the vacuum vector: `E(λ) ≤ e₀ + λ B_{i₀i₀}` | `branch_energy_le_vacuum` |
| | the quadratic form of a Hermitian matrix in its eigenbasis: `v ⬝ᵥ (N *ᵥ v) = ∑ j, μ_j * (⟪b_j, v⟫)²` | `quadForm_eigenbasis` |
| | the **quantitative variational gap**: on the orthocomplement of `V(λ)` the form of `A + λB - E(λ)` is at least `7δ/16 ‖w‖²`; strict inequality off the branch line | `rayleigh_gap_form`, `rayleigh_lt_of_not_mem` |
| | the gap in quotient form: for `w ⊥ V(λ)`, `w ≠ 0`, the Rayleigh quotient of `w` is `≥ E(λ) + 7δ/16` | `rayleigh_gap_div` |
| | the gap off the branch line: `q(v) - E(λ)‖v‖² ≥ (7δ/16)‖w‖²` for the orthogonal projection `w` of `v` | `rayleigh_gap_proj` |
| | geometric comparison: `|g k| ≤ c r^k` (`r < 1`) gives `|∑' g| ≤ c (1 - r)⁻¹` | `tsum_abs_le_geom` |
| `YangMills.Flow` | the gap profile of the flow: `m(λ) = 2 μ(λ) / √λ` | `halvingMap` |
| | if `μ` is continuous on `(0, λ₀]`, `μ λ₀ > 0` and `μ(λ)/√λ → 0` at `0⁺`, then `m` takes the value `m(λ₀)/2` on `(0, λ₀)` | `exists_halving_point` |
| | uniqueness of the halving point under `StrictMonoOn (halvingMap mu) (Ioo 0 lam0)`; existence and uniqueness together | `halving_point_unique`, `existsUnique_halving_point` |
| `YangMills.FlowUp` | the halving map at the **upper (zero-gap) end**: `m → 0` at `λ_c⁻` from `μ(λ)/√λ → 0`, and `m` is continuous on `[λ₀, λ_c]` when `λ₀ > 0` | `halvingMap_tendsto_zero_up`, `continuousOn_halvingMap_Icc`, `exists_halvingMap_lt` |
| | the range of `m` on `(λ₀, λ_c)` contains `(0, m(λ₀))`; the halving equation `m(λ') = m(λ₀)/2` is solvable in `(λ₀, λ_c)`, uniquely under strict monotonicity on `(λ₀, λ_c)`; existence and uniqueness together | `range_subset_up`, `exists_halving_point_up`, `halving_point_unique_up`, `existsUnique_halving_point_up` |
| | the halving step from any `λ < λ_c` has a solution in `(λ, λ_c)`; for every `n`, `λ_n ∈ (λ₀, λ_c)` with `m(λ_n) = m(λ₀)/2^(n+1)` | `exists_halving_step_up`, `exists_halving_iterate_up` |
| `YangMills.Spin` | the spin-`j` space: homogeneous binary forms of degree `j`, `V_j := MvPolynomial.homogeneousSubmodule (Fin 2) K j` | `spinSpace`, `mem_spinSpace` |
| | `dim V_j = j + 1` (via `basisRestrictSupport` and `Finset.Nat.card_antidiagonal`) | `spinSpace_finrank`, `degreeFin2Equiv` |
| | the `sl₂` triple on binary forms: `e = X 0 * pderiv 1`, `f = X 1 * pderiv 0`, `h = X 0 * pderiv 0 - X 1 * pderiv 1`, preserving each `V_j`, with `⁅e,f⁆ = h`, `⁅h,e⁆ = 2e`, `⁅h,f⁆ = -2f` | `spinE`, `spinF`, `spinH`, `spinE_mem`, `spinF_mem`, `spinH_mem`, `spinE_comm_spinF`, `spinH_comm_spinE`, `spinH_comm_spinF` |
| | the highest-weight vector `X 0 ^ j`: `h`-eigenvalue `j`, annihilated by `e` | `spinH_X0_pow`, `spinE_X0_pow` |
| | the Casimir `J² = (1/4) h² + (1/2)(ef+fe)` has eigenvalue `j(j+2)/4` on `V_j` (for `p ∈ spinSpace K j`) | `spinCasimir`, `spinCasimir_apply` |
| | the weight string `f^i (X 0 ^ j) = (j.descFactorial i) • X 0 ^ (j-i) * X 1 ^ i`, linearly independent and spanning `V_j` | `spinWeight`, `spinWeight_eq`, `spinWeight_linearIndependent`, `spinWeight_span` |
| | the weight-string basis of `V_j` (the `f`-orbit of the highest-weight vector) | `spinWeightBasis` |
| `YangMills.CutSub` | the coordinate subspace of the level cut: `v ∈ cutSub lev L ↔ ∀ i, L < lev i → v i = 0` | `cutSub`, `mem_cutSub` |
| | the compressed matrix `P B P` preserves the cut subspace | `cutSub_invariant` |
| | a symmetric `B` whose cut is nonempty has an eigenvector **supported in the cut** | `cutSub_exists_eigenvector` |
| `YangMills.Tensor` | the diagonal `sl₂` action on a tensor square of binary forms: `e ⊗ 1 + 1 ⊗ e` etc. | `tensorE`, `tensorF`, `tensorH` |
| | it is again an `sl₂` triple: `⁅E,F⁆ = H`, `⁅H,E⁆ = 2E`, `⁅H,F⁆ = -2F` | `tensorE_comm_tensorF`, `tensorH_comm_tensorE`, `tensorH_comm_tensorF` |
| | the highest-weight vector of the tensor square: `X 0 ^ j ⊗ X 0 ^ k` is killed by `E` and has `H`-eigenvalue `j + k` | `tensorE_high`, `tensorH_high` |
| `YangMills.CG` | the Clebsch–Gordan map `V_{j+k} → V_j ⊗ V_k`: on the weight-string basis `f^i (X 0 ^ (j+k)) ↦ f^i (X 0 ^ j ⊗ X 0 ^ k)` | `cgMap`, `cgMap_spinWeight`, `cgMap_high` |
| | it is `sl₂`-equivariant (`f`, `h` and `e`) | `cgMap_spinF`, `cgMap_spinH`, `cgMap_spinE` |
| | it is **injective**: `V_{j+k}` sits inside `V_j ⊗ V_k` as an irreducible (left inverse: multiplication of polynomials) | `cgMap_injective`, `mulTensor_cgMap` |
| `YangMills.CGDecomp` | the graded piece `V_j ⊗ V_k` as the submodule `tensorPiece`, spanned by the monomials `monoTensor a b` | `tensorPiece`, `monoTensor`, `monoTensor_mem`, `monoTensor_mem_nat` |
| | the weight of a monomial is `2(a+b) − (j+k)`, and `tensorPiece` is invariant under `tensorF` and `tensorE` | `spinH_monomial`, `spinH_X0_pow_mul_X1_pow`, `tensorH_monoTensor`, `tensorPiece_tensorF`, `tensorPiece_tensorE`, `tensorF_pow_mem_tensorPiece` |
| | a monomial basis `tensorMonomialBasis` and the dimension `tensorPiece_finrank : finrank = (j+1)(k+1)` | `monoIndex`, `monoIndex_injective`, `tensorMonomialBasis`, `tensorMonomialBasis_apply`, `monoTensor_linearIndependent`, `tensorPiece_finrank` |
| | `cgMap` lands in the graded piece, and the top vector `X 0 ^ j ⊗ X 0 ^ k` lies in it | `cgMap_spinWeightBasis`, `cgMap_mem_tensorPiece`, `high_mem_tensorPiece` |
| | the **second highest-weight vector** `nextHigh j k` (`j, k ≥ 1`): annihilated by `tensorE`, weight `j+k−2`, nonzero in char 0, killed by `mulTensor`, and **not in the range of `cgMap`** | `nextHigh`, `tensorE_nextHigh`, `tensorH_nextHigh`, `nextHigh_mem_tensorPiece`, `nextHigh_ne_zero`, `mulTensor_nextHigh`, `nextHigh_not_mem_range` |
| | the multiplicity-free dimension count `(j+1)(k+1) = ∑_{r < min j k + 1} (j+k−2r+1)` and its `finrank` form | `finrank_sum_aux`, `tensorPiece_finrank_sum`, `tensorPiece_finrank_eq_sum` |
| `YangMills.CGSecond` | the `tensorF`-string through `nextHigh` (`j, k ≥ 1`): `tensorH`-weights `j+k−2−2m`, the `tensorE`-action `e f^{n+1} v = (n+1)(j+k−2−n) f^n v`, and nonzero vectors up to `m ≤ j+k−2` | `tensorH_tensorF_pow_nextHigh`, `tensorE_tensorF_pow_nextHigh_succ`, `tensorF_pow_nextHigh_ne_zero` |
| | auxiliary facts on the string and on `tensorF^m` of a simple tensor, and vanishing past the top index | `spinF_pow_X0_pow_mul_X1_pow`, `spinF_pow_X0_pow_mul_X1_pow_eq_zero`, `spinF_pow_X0_pow_mul_X1`, `spinF_pow_X0_pow_mul_X1_eq_zero`, `tensorF_pow_tmul`, `tensorF_pow_nextHigh_eq_zero` |
| | the **second Clebsch–Gordan map** `cgMap₂ : V_{j+k−2} → V_j ⊗ V_k`, sending `f^i (X 0 ^ (j+k−2))` to `f^i (nextHigh)`; its values on the weight-string basis and the highest-weight vector; `sl₂`-equivariant (`f`, `h`, `e`) | `cgMap₂`, `cgMap₂_spinWeight`, `cgMap₂_high`, `cgMap₂_spinF`, `cgMap₂_spinH`, `cgMap₂_spinE` |
| | the string is linearly independent and the second map is **injective** | `linearIndependent_tensorF_nextHigh`, `cgMap₂_injective` |
| | `mulTensor` on the string; the image of `cgMap₂` is **disjoint from `range (cgMap)`**, and `finrank = (j+k+1) + (j+k−1)` | `mulTensor_tensorF_pow`, `mulTensor_cgMap₂`, `disjoint_range_cgMap_cgMap₂`, `finrank_range_sup` |
| `YangMills.CGDet` | the **determinant vector** `detVec = X 0 ⊗ X 1 − X 1 ⊗ X 0`: killed by `tensorE`, `tensorH`, `tensorF` and `mulTensor`, nonzero in characteristic `0`, of bidegree `(1,1)` (`detVec ∈ tensorPiece j k ↔ j = 1 ∧ k = 1`) | `detVec`, `tensorE_detVec`, `tensorH_detVec`, `tensorF_detVec`, `mulTensor_detVec`, `detVec_ne_zero`, `detVec_mem_tensorPiece_one`, `detVec_not_mem_tensorPiece`, `detVec_mem_tensorPiece_iff` |
| | auxiliary facts on `X 0`, `X 1`, the monomial and tensor bases, and the index identities at `1, 1` | `spinE_X0`, `spinE_X1`, `spinF_X0`, `spinF_X1`, `spinH_X0`, `spinH_X1`, `basisMonomials_add_single`, `basisTensor_mul`, `tensorBasis_X0_X1`, `tensorBasis_X1_X0`, `monoIndex_eq_single_zero_one`, `monoIndex_eq_single_one_one` |
| | the **third highest-weight vector** `nextHigh₂ j k = D²(X 0^{j−2} ⊗ X 0^{k−2})` (`j, k ≥ 2`): annihilated by `tensorE`, `tensorH`-weight `j+k−4`, nonzero in characteristic `0`, killed by `mulTensor`, in `tensorPiece j k`, and **not in `range (cgMap j k)`** | `nextHigh₂`, `tensorE_nextHigh₂`, `tensorH_nextHigh₂`, `nextHigh₂_ne_zero`, `mulTensor_nextHigh₂`, `nextHigh₂_mem_tensorPiece`, `nextHigh₂_not_mem_range_cgMap` |
| | the `tensorF`-string through `nextHigh₂`: `tensorH`-weights `j+k−4−2m`, the `tensorE`-action, and nonzero vectors; auxiliary facts on `X 0^a X 1²` and `tensorH` on a simple tensor | `tensorH_tensorF_pow_nextHigh₂`, `tensorE_tensorF_pow_nextHigh₂_succ`, `tensorF_pow_nextHigh₂_ne_zero`, `spinE_X0_pow_mul_X1_sq`, `spinH_X0_pow_mul_X1_sq`, `tensorH_X0_pow_mul_tmul` |
| `YangMills.CGGen` | the general determinant power `detPow r = D^r`: killed by `tensorE` and `tensorH`, killed by `mulTensor` for `r > 0`, nonzero in characteristic `0`, in `tensorPiece r r`; `detPow 0 = 1 ⊗ 1`, `detPow 1 = detVec` | `detPow`, `detPow_zero`, `detPow_one`, `tensorE_detPow`, `tensorH_detPow`, `mulTensor_detPow`, `detPow_ne_zero`, `detPow_mem_tensorPiece` |
| | the **general highest-weight vectors** `topVec j k r = D^r (X 0^{j−r} ⊗ X 0^{k−r})` (`r ≤ min j k`): annihilated by `tensorE`, `tensorH`-weight `j+k−2r`, nonzero in characteristic `0`, in `tensorPiece j k`, killed by `mulTensor` for `r > 0`, and **not in `range (cgMap j k)`** for `r > 0`; `topVec 0 = X 0^j ⊗ X 0^k`, `topVec 1 = nextHigh`, `topVec 2 = nextHigh₂` | `topVec`, `topVec_zero`, `topVec_one`, `topVec_two`, `tensorE_topVec`, `tensorH_topVec`, `topVec_ne_zero`, `mulTensor_topVec`, `topVec_mem_tensorPiece`, `topVec_not_mem_range_cgMap` |
| | the `tensorF`-string through `topVec`: `tensorH`-weights `j+k−2r−2m`, and the linear independence of `topVec j k r` over `r ≤ s` | `tensorH_tensorF_pow_topVec`, `linearIndependent_topVec` |
| `YangMills.CGThird` | the **third Clebsch–Gordan map** `cgMap₃ : V_{j+k−4} → V_j ⊗ V_k` (`j, k ≥ 2`), sending `f^i (X 0 ^ (j+k−4))` to `f^i (nextHigh₂)`; its values on the weight-string basis and the highest-weight vector; `sl₂`-equivariant (`f`, `h`, `e`) | `cgMap₃`, `cgMap₃_spinWeight`, `cgMap₃_high`, `cgMap₃_spinF`, `cgMap₃_spinH`, `cgMap₃_spinE` |
| | the string `tensorF^m (nextHigh₂)` vanishes past the top index and is linearly independent; `cgMap₃` is **injective**; `mulTensor` on the string | `tensorF_pow_nextHigh₂_eq_zero`, `linearIndependent_tensorF_nextHigh₂`, `cgMap₃_injective`, `mulTensor_cgMap₃` |
| | `range (cgMap₃)` is **disjoint from `range (cgMap)`**, and `finrank = (j+k+1) + (j+k−3)` | `disjoint_range_cgMap_cgMap₃`, `finrank_range_sup₃` |
| `YangMills.KerE` | kernels on the spin-`m` space: `e` kills only multiples of `X 0^m`, `f` only multiples of `X 1^m` | `spinE_eq_zero_iff`, `spinF_eq_zero_iff` |
| | the kernel of `tensorE` on `range (cgMap)` is the span of `X 0^j ⊗ X 0^k`; on `range (cgMap₂)` the span of `nextHigh`; `nextHigh` is not proportional to `nextHigh₂`; the kernel on the top two summands | `ker_tensorE_range_cgMap`, `ker_tensorE_range_cgMap₂`, `nextHigh_not_proportional_nextHigh₂`, `ker_tensorE_range_cgMap_top_two` |
| `YangMills.PieceWeight` | the `tensorH`-eigenvalue of a nonzero vector in `tensorPiece j k` is a monomial weight `2(a+b) − (j+k)`, and in particular `|μ| ≤ j+k` | `tensorH_eigenvalue_of_mem_tensorPiece`, `tensorH_eigenvalue_le` |
| | nilpotence on the graded piece: `tensorE^(j+k+1) = 0` and `tensorF^(j+k+1) = 0` on `tensorPiece j k` (and the weaker `tensorE^(2(j+k)+1) = 0`) | `tensorE_pow_eq_zero_of_mem_tensorPiece`, `tensorF_pow_eq_zero_of_mem_tensorPiece`, `tensorE_pow_eq_zero_of_mem_tensorPiece'` |
| | the **highest-weight-vector theorem**: every nonzero `tensorE`-invariant subspace of `tensorPiece j k` contains a nonzero vector killed by `tensorE`; with `tensorF`-invariance as well, a `tensorH`-eigenvector of top weight | `exists_highest_weight_of_le`, `exists_top_weight_of_le` |
| `YangMills.CGStr` | the `tensorF`-string through `topVec j k r` (`r ≤ min j k`): the `tensorE`-action `e f^{n+1} v = (n+1)(j+k−2r−n) f^n v`, vanishing one step past its length, nonzero below the top index, and linear independence | `tensorE_tensorF_pow_topVec_succ`, `tensorF_pow_topVec_eq_zero`, `tensorF_pow_topVec_ne_zero`, `linearIndependent_tensorF_topVec` |
| | the **general Clebsch–Gordan map** `cgMapGen : V_{j+k−2r} → V_j ⊗ V_k` for every `r ≤ min j k`, sending `f^i (X 0 ^ (j+k−2r))` to `f^i (topVec j k r)`; its values on the weight-string basis and the highest-weight vector; `sl₂`-equivariant (`f`, `h`, `e`) | `cgMapGen`, `cgMapGen_spinWeight`, `cgMapGen_high`, `cgMapGen_spinF`, `cgMapGen_spinH`, `cgMapGen_spinE` |
| | `cgMapGen` is **injective**; `mulTensor` kills its image for `r > 0`; it recovers `cgMap` and `cgMap₂` at `r = 0, 1`; its range is disjoint from `range (cgMap)` | `cgMapGen_injective`, `mulTensor_cgMapGen`, `cgMapGen_zero`, `cgMapGen_one`, `disjoint_range_cgMap_cgMapGen` |
| `YangMills.WeightSpace` | the `tensorH`-weight space `weightSpace K j k m` at weight `2m − (j+k)`, and its membership criterion `mem_weightSpace` | `weightSpace`, `mem_weightSpace` |
| | the dimension of the weight space inside `tensorPiece j k` is the number of monomial pairs `(a,b)` with `a + b = m`, the trapezoid count `min j m + 1 − (m − k)`, and summing over the weights recovers `(j+1)(k+1)` | `finrank_weightSpace`, `card_weightPairs`, `sum_finrank_weightSpace` |
| | the top weight `j+k` is `1`-dimensional, and the weight `j+k−2r` has multiplicity `r + 1` | `finrank_weightSpace_top`, `finrank_weightSpace_eq` |
| `YangMills.CGKer` | each summand `range (cgMapGen j k r)` lies in the graded piece; the kernel of `tensorE` on the `r`-th summand is the line of `topVec j k r`; the highest-weight vectors of distinct summands are not proportional | `cgMapGen_mem_tensorPiece`, `ker_tensorE_range_cgMapGen`, `topVec_not_proportional` |
| | the summands `range (cgMapGen j k r)` are **pairwise disjoint** inside `V_j ⊗ V_k` | `disjoint_range_cgMapGen` |
| | every `tensorH`-weight of a vector in the `r`-th summand is `j+k−2r−2i` with `i ≤ j+k−2r` | `range_cgMapGen_le_weights` |
| `YangMills.WeightProj` | the weight projection `weightProj K j k m` of the graded piece: on the monomial basis it keeps the pairs `a + b = m` | `weightProj`, `weightProj_apply_basis` |
| | it lands in the weight space, is idempotent, and the projections sum to the identity | `tensorH_weightProj`, `weightProj_idem`, `sum_weightProj` |
| | a vector is fixed by `weightProj` iff it is a `tensorH`-eigenvector of weight `2m − (j+k)` | `weightProj_eq_self_of_eigen`, `eigen_of_weightProj_eq_self` |
| | the top-weight projection fixes `topVec j k r`; its rank is the monomial count; the top-weight projection of `f^i topVec r` is the identity at `i = 0` and `0` for `i > 0` | `weightProj_topVec`, `finrank_range_weightProj`, `weightProj_tensorF_pow_topVec` |
| `YangMills.CGComplete` | a `tensorH`-eigenvector of another weight is killed by the weight projection; the top-weight projection of the `r`-th summand kills the summands of smaller highest weight | `weightProj_eq_zero_of_eigen_of_ne`, `weightProj_cgMapGen_of_lt` |
| | the `r`-th summand meets the span of all summands above it trivially; the span of all summands has dimension `(j+1)(k+1)`; and the graded piece is the supremum of the summands | `disjoint_range_cgMapGen_iSup`, `finrank_iSup_range_cgMapGen`, `tensorPiece_eq_iSup_range_cgMapGen` |
| | the combined Clebsch–Gordan map `(∀ r, V_{j+k−2r}) → V_j ⊗ V_k`: its values, injectivity, and range the graded piece: `V_j ⊗ V_k ≅ ⊕_r V_{j+k−2r}` | `cgMapSum`, `cgMapSum_apply`, `cgMapSum_injective`, `range_cgMapSum` |
| `YangMills.Cut` (spectral facts) | `E₀` is an eigenvalue and `E₀ ≤` every eigenvalue | `ground_mem`, `ground_le` |
| | the gap is the excess of an excited eigenvalue, `μ ≥ 0` | `gap_eq_excess`, `gap_nonneg` |
| | `μ = 0` iff the ground state is degenerate | `gap_eq_zero_iff` |
| | `μ > 0` as soon as an eigenvalue lies strictly above the ground energy | `gap_pos_of_exists_gt` |
| `YangMills.Floors` | `Sp(2) ≅ SO(5)`: `C₂ = p²/2 + pq/2 + q²/4 + 3p/2 + q` | `c2Sp2` |
| | `Sp(2)` floor at `k = 1,2,3,4`: `5/4, 3, 21/4, 8` (eq. 58) | `sp2_floor_one` … `sp2_floor_four`, `sp2_adjoint` |
| | `Sp(3)` floor at `k = 1,2,3,4`: `7/4, 4, 27/4, 10` | `c2Sp3`, `sp3_floor_one` … `sp3_floor_four`, `sp3_adjoint` |
| | `SO(7)` floor at `k = 1,2,3,4`: `21/8, 6, 10, 117/8` | `c2SO7`, `so7_floor_one` … `so7_floor_four`, `so7_adjoint` |
| | `F₄` floor at `k = 1,2,3,4`: `6, 13, 21, 30` | `c2F4`, `f4_floor_one` … `f4_floor_four`, `f4_adjoint` |
| `YangMills.FloorRank2` | the `C₂` floor at every level for `Sp(2)`: `min_{p+q=k} C₂ = k²/4 + k`, attained at `(0,k)` | `sp2_floor_all` |
| | `G₂`: `min_{p+q=k} C₂ = k²/3 + 5k/3`, attained at `(0,k)` | `g2_floor_all` |
| | the same in the `½ c_G k² + c_0 k` form (`eq:gen-floor`) | `sp2_floor_growth`, `g2_floor_growth` |
| `YangMills.FloorRank3` | the `C₂` floor at every level for `Sp(3)`: `min_{p+q+s=k} C₂ = k²/4 + 3k/2`, attained at `(k,0,0)` | `sp3_floor_all` |
| | `SO(7)` growth: `k²/3 + 9k/4 ≤ C₂` | `so7_floor_growth` |
| | `Sp(3)` growth: `k²/4 + 3k/2 ≤ C₂` | `sp3_floor_growth` |
| `YangMills.FloorRank4` | the `C₂` floor at every level for `F₄`: `min_{p+q+s+t=k} C₂ = k²/2 + 11k/2`, attained at `(k,0,0,0)` | `f4_floor_all` |
| | `SU(4)` growth (`eq:sn-floor`): `k²/8 + 3k/2 ≤ C₂` | `su4_floor_growth`, `su4_floor_sn` |
| | `F₄` growth: `k²/2 + 11k/2 ≤ C₂` | `f4_floor_growth` |
| `YangMills.DressingSeries` | the dressing equation `e^{-D} H e^{D}\|0⟩ = E\|0⟩` as a formal power series in `λ`, with `H = H₀ + λH₁` | `hamSer`, `expSer`, `conjSer`, `DressingEq` |
| | the coefficientwise exponential `expSer` of a zero-constant-term series has zero constant term, and the conjugation `conjSer D X = e^{-D} X e^{D}` has zero constant term | `expSer_coeff_zero`, `conjSer_coeff_zero` |
| | the order-`n` coefficient of `expSer D` depends only on `D₁,…,Dₙ` | `expSer_coeff_eq_of_coeff_eq` |
| | the order-`n+1` coefficient of `conjSer D H` is `H₀ D_{n+1} − D_{n+1} H₀ + resTerm`, the remainder depending only on `D₁,…,Dₙ` | `resTerm`, `conjSer_coeff_succ`, `resTerm_congr` |
| | the recursion at order `n+1`: `(H₀ − E₀)(D_{n+1}\|0⟩) = E_{n+1}\|0⟩ − Rₙ\|0⟩`, with the stretched solves `E_{n+1} = ℓ(Rₙ\|0⟩)/ℓ(\|0⟩)` and `Q(D_{n+1}\|0⟩) = −G(Q(Rₙ\|0⟩))` | `recursion`, `recursion'`, `recursion_E`, `recursion_D` |

## Audit

`out` of `lake env lean YangMills/Audit.lean`:

```
'YangMills.plaqLinks_isMask' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.even_incidence_symmDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.isMask_toggle' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.parity_cutX_toggle' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.parity_cutY_toggle' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.plaqLinks_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.signGauge_plaq_toggle' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.invariant_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.clock_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.clock_eigenvalues_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.signGauge_plaq_toggleSign' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.clockGap_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.resolvent_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.delta_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.combes_thomas' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.reach_le' depends on axioms: [propext, Quot.sound]
'YangMills.reach_zero_le' depends on axioms: [propext, Quot.sound]
'YangMills.reach_trans' depends on axioms: [propext]
'YangMills.level_eq_firstRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.casimir2_sl2' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su2_ramp' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.casimir2_su3' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su3_casimir_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su3_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su3_floor_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su3_floor_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.casimir2_su4_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su4_floor_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su4_floor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su4_floor_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su4_floor_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.step_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finite_level_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_level_set_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_level_le_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_level_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.g2_casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.g2_floor_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.g2_floor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.g2_floor_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.g2_floor_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mul_trace_sub_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.trace_mul_add_trace_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.coefMat_level_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.coefMat_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_coefMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_coefMat_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cut_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.coefMat_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.coefMat_diag_odd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.trace_coefMat_odd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.supp_vk' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.series_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.series_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pert_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pert_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pert_sign_grading' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.ground_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.ground_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.gap_eq_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.gap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.gap_pos_of_exists_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp2_floor_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp2_floor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp2_floor_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp2_floor_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp2_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp3_floor_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp3_floor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp3_floor_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp3_floor_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp3_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.so7_floor_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.so7_floor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.so7_floor_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.so7_floor_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.so7_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.f4_floor_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.f4_floor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.f4_floor_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.f4_floor_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.f4_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.coefMat_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.levProj_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mul_levProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cutEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cutEntry_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cutEntry_of_not_le_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cutEntry_of_not_le_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertState_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_succ_i0' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_pertV_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.K_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.gap_eq_sInf_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Cut.excess_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pert_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.catalan_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_Icc_one_eq_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.catalan_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.catalan_le_four_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pert_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_bound_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_bound_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ne_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.summable_pertE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.summable_pertV' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.summable_pertE_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.summable_pertV_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tsum_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_range_mul_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tsum_eigen_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tsum_eigen_rayleigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tsum_eigen_rayleigh_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_two_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.quad_form_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tsum_eigen_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_vacuum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertV_norm_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tsum_eigen_mem'' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tsum_abs_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_vec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_unique_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_at_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.normalise_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pertE_close' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_branch_is_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.compress_row_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.compress_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cut_branch_is_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cut_bound_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_vacuum_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_branch_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_branch_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cut_branch_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cut_branch_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cut_ground_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.branch_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.branchMat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.branchMat_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.branchMat_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_min_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cut_rayleigh_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.branch_energy_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulVec_eq_zero_of_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.branchMat_sub_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.branch_energy_le_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.euc_inner_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.euc_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eucLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.quadForm_eigenbasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_gap_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_lt_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_gap_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rayleigh_gap_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.halvingMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exists_halving_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.halving_point_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.existsUnique_halving_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.halvingMap_tendsto_zero_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.continuousOn_halvingMap_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exists_halvingMap_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.range_subset_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exists_halving_point_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.halving_point_unique_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.existsUnique_halving_point_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exists_halving_step_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exists_halving_iterate_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mem_spinSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finsuppFin2Equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.degree_finsupp_fin2' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.degreeFin2Equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinSpace_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pderiv_comm_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.homog_X_mul_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_comm_spinF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_comm_spinE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_comm_spinF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinCasimir' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinD' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_spinH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_spinF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_spinE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinD_spinD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinCasimir_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinD_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinD_spinD_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinCasimir_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_X0_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_X0_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinCasimir_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pderiv_X0_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pderiv_0_X1_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_X0_pow_mul_X1_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.X0_pow_mul_X1_pow_eq_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeight_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeight_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeight_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeightBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeightBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeightBasis_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cutSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mem_cutSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cutSub_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cutSub_exists_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_comm_spinF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_comm_spinE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_comm_spinF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_comm_tensorF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_comm_tensorE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_comm_tensorF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_spinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinWeight_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tFL' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tFR' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_eq_tFL_add_tFR' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.commute_tFL_tFR' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tFL_pow_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tFR_pow_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_X0_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_X0_tmul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_tensorF_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_tensorF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_tensorF_pow_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_spinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_spinWeight_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_comm_tensorF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_comm_tensorF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_tensorF_pow_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_tensorF_pow_X0_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_spinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinFSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinFSub_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinFSub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinHSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinHSub_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinHSub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinESub' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinESub_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinESub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_spinF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_cgMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_spinH' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_spinE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoTensor_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoTensor_mem_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pderiv_X1_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.pderiv_1_X0_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_X0_pow_mul_X1_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_X0_pow_mul_X1_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_monoTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_monoTensor_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorPiece_tensorF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_monoTensor_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorPiece_tensorE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoIndex_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.basisMonomials_monoIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorBasis_apply_monoIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoTensor_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorMonomialBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorMonomialBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorPiece_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.high_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_spinWeightBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_X0_pow_mul_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_X0_pow_mul_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_nextHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_nextHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_nextHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh_not_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_sum_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorPiece_finrank_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorPiece_finrank_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_tensorF_pow_nextHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_tensorF_pow_nextHigh_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_nextHigh_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_pow_X0_pow_mul_X1_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_pow_X0_pow_mul_X1_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_pow_X0_pow_mul_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_pow_X0_pow_mul_X1_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_nextHigh_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₂_spinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₂_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₂_spinF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₂_spinH' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₂_spinE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.linearIndependent_tensorF_nextHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₂_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_tensorF_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_cgMap₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.disjoint_range_cgMap_cgMap₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_range_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.basisMonomials_add_single' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.basisTensor_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorBasis_X0_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorBasis_X1_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_detVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_detVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_detVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_detVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detVec_mem_tensorPiece_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoIndex_eq_single_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.monoIndex_eq_single_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detVec_not_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detVec_mem_tensorPiece_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_X0_pow_mul_X1_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinH_X0_pow_mul_X1_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_X0_pow_mul_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_nextHigh₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_nextHigh₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh₂_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_nextHigh₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh₂_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh₂_not_mem_range_cgMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_tensorF_pow_nextHigh₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_tensorF_pow_nextHigh₂_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_nextHigh₂_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_eigenvalue_of_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_eigenvalue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_pow_eq_zero_of_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_eq_zero_of_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exists_highest_weight_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_pow_eq_zero_of_mem_tensorPiece'' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exists_top_weight_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detPow_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detPow_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_detPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_detPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_detPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detPow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.detPow_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec_not_mem_range_cgMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_tensorF_pow_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.linearIndependent_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_nextHigh₂_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₃' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₃_spinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₃_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₃_spinF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₃_spinH' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₃_spinE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.linearIndependent_tensorF_nextHigh₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMap₃_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_cgMap₃' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.disjoint_range_cgMap_cgMap₃' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_range_sup₃' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinE_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.spinF_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ker_tensorE_range_cgMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ker_tensorE_range_cgMap₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nextHigh_not_proportional_nextHigh₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ker_tensorE_range_cgMap_top_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorE_tensorF_pow_topVec_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_topVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorF_pow_topVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.linearIndependent_tensorF_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_spinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_spinF' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_spinH' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_spinE' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mulTensor_cgMapGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.disjoint_range_cgMap_cgMapGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.mem_weightSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_weightSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_weightPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_finrank_weightSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_weightSpace_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_weightSpace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapGen_mem_tensorPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ker_tensorE_range_cgMapGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.topVec_not_proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.disjoint_range_cgMapGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.range_cgMapGen_le_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj_apply_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorH_weightProj' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_weightProj' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj_eq_self_of_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.eigen_of_weightProj_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_range_weightProj' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj_tensorF_pow_topVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj_eq_zero_of_eigen_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.weightProj_cgMapGen_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.disjoint_range_cgMapGen_iSup' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.finrank_iSup_range_cgMapGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tensorPiece_eq_iSup_range_cgMapGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapSum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.cgMapSum_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.range_cgMapSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp2_floor_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.g2_floor_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp2_floor_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.g2_floor_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp3_floor_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.so7_floor_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sp3_floor_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.f4_floor_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su4_floor_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.su4_floor_sn' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.f4_floor_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Animal' depends on axioms: [propext, Quot.sound]
'YangMills.animalInc' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.animalMask' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAnimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.animalMask_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAnimal_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.animalInc_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.animalMask_symmDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.animalMask_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAnimal_symmDiff_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAnimal_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAnimal_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAnimal_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.animalMask_isMask' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_animalMask_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.steps_eq_toggleAnimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.isMask_toggleAnimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_eq_one_iff' depends on axioms: [propext, Quot.sound]
'YangMills.Exc' does not depend on any axioms
'YangMills.vac' does not depend on any axioms
'YangMills.excSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAt' does not depend on any axioms
'YangMills.tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ind' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tau_vac' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ind_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tau_vac_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAt_eq_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tau_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tau_union_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tau_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.toggleAt_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tau_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.excSupport_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tau_comm_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tauLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tauLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tauLin_basis_vac' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tauLin_comm_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.tauLin_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.hamSer' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.expSer' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.conjSer' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.expSer_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.expSer_coeff_eq_of_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.conjSer_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.resTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.conjSer_coeff_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.resTerm_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.DressingEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.recursion'' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.recursion_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.recursion_D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`: every declaration depends only on the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); the three `reach` lemmas and the
two `Animals` declarations `Animal`, `card_eq_one_iff` use fewer, and the three
`ToggleAlgebra` definitions `Exc`, `vac`, `toggleAt` depend on no axiom.
