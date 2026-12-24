import Mathlib

/-!
# YangMills.Spin

The spin-`j` space: homogeneous polynomials of degree `j` in two variables, and
the computation of its dimension `j + 1`.

## Main results

* `YangMills.spinSpace`: the spin-`j` space, as homogeneous polynomials of degree `j` in two
  variables.
* `YangMills.mem_spinSpace`: membership in the spin-`j` space is homogeneity of degree `j`.
* `YangMills.spinSpace_finrank`: the spin-`j` space has dimension `j + 1`.
* `YangMills.spinE`, `YangMills.spinF`, `YangMills.spinH`: the `sl₂` raising, lowering and
  Cartan operators on binary forms.
* `YangMills.spinE_mem`, `YangMills.spinF_mem`, `YangMills.spinH_mem`: these operators preserve
  the spin-`j` space.
* `YangMills.spinE_comm_spinF`, `YangMills.spinH_comm_spinE`, `YangMills.spinH_comm_spinF`: the
  `sl₂` commutation relations.
-/

namespace YangMills

open Finset

variable {K : Type*} [Field K]

/-- The spin-`j` space: homogeneous polynomials of degree `j` in two variables. -/
noncomputable def spinSpace (K : Type*) [Field K] (j : ℕ) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) K j

theorem mem_spinSpace {j : ℕ} (p : MvPolynomial (Fin 2) K) :
    p ∈ spinSpace K j ↔ p.IsHomogeneous j :=
  MvPolynomial.mem_homogeneousSubmodule j p

/-! ### Counting the degree-`j` monomials in two variables -/

/-- The `Fin 2`-indexed finsupp determined by its two coordinates. -/
noncomputable def finsuppFin2Equiv : (Fin 2 →₀ ℕ) ≃ (ℕ × ℕ) where
  toFun d := (d 0, d 1)
  invFun p := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  left_inv d := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    simp

lemma degree_finsupp_fin2 (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- The degree-`j` finsupps on `Fin 2` biject with the antidiagonal of `j`. -/
noncomputable def degreeFin2Equiv (j : ℕ) :
    ↥{d : Fin 2 →₀ ℕ | d.degree = j} ≃ ↥(Finset.HasAntidiagonal.antidiagonal j) :=
  finsuppFin2Equiv.subtypeEquiv (fun d => by
    simp only [Set.mem_ofPred_eq, degree_finsupp_fin2,
      Finset.HasAntidiagonal.mem_antidiagonal]
    rfl)

theorem spinSpace_finrank (j : ℕ) : Module.finrank K (spinSpace K j) = j + 1 := by
  have hS : spinSpace K j =
      MvPolynomial.restrictSupport K {d : Fin 2 →₀ ℕ | d.degree = j} := by
    unfold spinSpace
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    rfl
  rw [hS, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  rw [Nat.card_congr (degreeFin2Equiv j), Nat.card_congr (Finset.Nat.antidiagonalEquivFin j)]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The `sl₂` action on binary forms -/

/-- Mixed partial derivatives on binary polynomials commute. -/
lemma pderiv_comm_poly {R : Type*} [CommSemiring R] {σ : Type*} (i j : σ)
    (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial s a =>
    simp only [MvPolynomial.pderiv_monomial]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have hexp : (s - Finsupp.single j 1) - Finsupp.single i 1 =
          (s - Finsupp.single i 1) - Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tsub_apply, Finsupp.single_apply, Nat.sub_sub, add_comm]
      rw [hexp]
      simp [Finsupp.tsub_apply, hij, hij.symm, mul_comm, mul_left_comm, mul_assoc]

/-- `X a * pderiv b` preserves homogeneous polynomials of degree `j`. -/
lemma homog_X_mul_pderiv {j : ℕ} {p : MvPolynomial (Fin 2) K}
    (hp : p.IsHomogeneous j) (a b : Fin 2) :
    (MvPolynomial.X a * MvPolynomial.pderiv b p).IsHomogeneous j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have hC : p = MvPolynomial.C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hp)
    rw [hC, MvPolynomial.pderiv_C, mul_zero]
    exact MvPolynomial.isHomogeneous_zero (Fin 2) K 0
  · have hp' : (MvPolynomial.pderiv b p).IsHomogeneous (j - 1) :=
      hp.pderiv (i := b)
    have hX : (MvPolynomial.X a : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X (R := K) a
    have hmul := hX.mul hp'
    have hdeg : 1 + (j - 1) = j := by omega
    rwa [hdeg] at hmul

/-- The raising operator `e = X 0 ∂/∂X 1` on binary forms. -/
noncomputable def spinE : Module.End K (MvPolynomial (Fin 2) K) :=
  LinearMap.mulLeft K (MvPolynomial.X 0) ∘ₗ
    (MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 :
      MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)

/-- The lowering operator `f = X 1 ∂/∂X 0` on binary forms. -/
noncomputable def spinF : Module.End K (MvPolynomial (Fin 2) K) :=
  LinearMap.mulLeft K (MvPolynomial.X 1) ∘ₗ
    (MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 :
      MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)

/-- The Cartan operator `h = X 0 ∂/∂X 0 - X 1 ∂/∂X 1` on binary forms. -/
noncomputable def spinH : Module.End K (MvPolynomial (Fin 2) K) :=
  LinearMap.mulLeft K (MvPolynomial.X 0) ∘ₗ
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 :
        MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)
    - LinearMap.mulLeft K (MvPolynomial.X 1) ∘ₗ
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 :
        MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)

/-- `e` preserves the spin-`j` space. -/
theorem spinE_mem (j : ℕ) {p : MvPolynomial (Fin 2) K} (hp : p ∈ spinSpace K j) :
    spinE p ∈ spinSpace K j := by
  rw [mem_spinSpace] at hp ⊢
  simpa [spinE] using homog_X_mul_pderiv (K := K) hp (a := 0) (b := 1)

/-- `f` preserves the spin-`j` space. -/
theorem spinF_mem (j : ℕ) {p : MvPolynomial (Fin 2) K} (hp : p ∈ spinSpace K j) :
    spinF p ∈ spinSpace K j := by
  rw [mem_spinSpace] at hp ⊢
  simpa [spinF] using homog_X_mul_pderiv (K := K) hp (a := 1) (b := 0)

/-- `h` preserves the spin-`j` space. -/
theorem spinH_mem (j : ℕ) {p : MvPolynomial (Fin 2) K} (hp : p ∈ spinSpace K j) :
    spinH p ∈ spinSpace K j := by
  rw [mem_spinSpace] at hp ⊢
  have h0 := homog_X_mul_pderiv (K := K) hp (a := 0) (b := 0)
  have h1 := homog_X_mul_pderiv (K := K) hp (a := 1) (b := 1)
  have hsub := h0.sub h1
  simpa [spinH] using hsub

/-- `⁅e, f⁆ = h`. -/
theorem spinE_comm_spinF :
    ⁅(spinE : Module.End K (MvPolynomial (Fin 2) K)),
      (spinF : Module.End K (MvPolynomial (Fin 2) K))⁆ =
      (spinH : Module.End K (MvPolynomial (Fin 2) K)) := by
  rw [Ring.lie_def]
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, LinearMap.sub_apply, spinE, spinF, spinH,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  change MvPolynomial.X 0 * MvPolynomial.pderiv 1 (MvPolynomial.X 1 * MvPolynomial.pderiv 0 p)
      - MvPolynomial.X 1 * MvPolynomial.pderiv 0 (MvPolynomial.X 0 * MvPolynomial.pderiv 1 p) =
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 p - MvPolynomial.X 1 * MvPolynomial.pderiv 1 p
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
  have hpp : MvPolynomial.pderiv (R := K) (σ := Fin 2) 1
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 p) =
      MvPolynomial.pderiv (R := K) (σ := Fin 2) 0
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 p) :=
    pderiv_comm_poly 1 0 p
  simp only [MvPolynomial.pderiv_X_self, one_mul]
  rw [hpp]
  ring

/-- `⁅h, e⁆ = 2 • e`. -/
theorem spinH_comm_spinE :
    ⁅(spinH : Module.End K (MvPolynomial (Fin 2) K)),
      (spinE : Module.End K (MvPolynomial (Fin 2) K))⁆ =
      (2 : K) • (spinE : Module.End K (MvPolynomial (Fin 2) K)) := by
  rw [Ring.lie_def]
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    spinE, spinH, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  change MvPolynomial.X 0 * MvPolynomial.pderiv 0
        (MvPolynomial.X 0 * MvPolynomial.pderiv 1 p)
      - MvPolynomial.X 1 * MvPolynomial.pderiv 1
        (MvPolynomial.X 0 * MvPolynomial.pderiv 1 p)
      - MvPolynomial.X 0 * MvPolynomial.pderiv 1
        (MvPolynomial.X 0 * MvPolynomial.pderiv 0 p
          - MvPolynomial.X 1 * MvPolynomial.pderiv 1 p)
    = (2 : K) • (MvPolynomial.X 0 * MvPolynomial.pderiv 1 p)
  rw [map_sub]
  simp only [MvPolynomial.pderiv_mul]
  simp
  have hpp : MvPolynomial.pderiv (R := K) (σ := Fin 2) 1
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 p) =
      MvPolynomial.pderiv (R := K) (σ := Fin 2) 0
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 p) :=
    pderiv_comm_poly 1 0 p
  rw [hpp]
  rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
  ring

/-- `⁅h, f⁆ = -2 • f`. -/
theorem spinH_comm_spinF :
    ⁅(spinH : Module.End K (MvPolynomial (Fin 2) K)),
      (spinF : Module.End K (MvPolynomial (Fin 2) K))⁆ =
      (-2 : K) • (spinF : Module.End K (MvPolynomial (Fin 2) K)) := by
  rw [Ring.lie_def]
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    spinF, spinH, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  change MvPolynomial.X 0 * MvPolynomial.pderiv 0
        (MvPolynomial.X 1 * MvPolynomial.pderiv 0 p)
      - MvPolynomial.X 1 * MvPolynomial.pderiv 1
        (MvPolynomial.X 1 * MvPolynomial.pderiv 0 p)
      - MvPolynomial.X 1 * MvPolynomial.pderiv 0
        (MvPolynomial.X 0 * MvPolynomial.pderiv 0 p
          - MvPolynomial.X 1 * MvPolynomial.pderiv 1 p)
    = (-2 : K) • (MvPolynomial.X 1 * MvPolynomial.pderiv 0 p)
  rw [map_sub]
  simp only [MvPolynomial.pderiv_mul]
  simp
  have hpp : MvPolynomial.pderiv (R := K) (σ := Fin 2) 0
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 p) =
      MvPolynomial.pderiv (R := K) (σ := Fin 2) 1
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 p) :=
    pderiv_comm_poly 0 1 p
  rw [hpp]
  rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
  ring

/-! ### The quadratic Casimir and highest-weight vectors -/

/-- The quadratic Casimir of the `sl₂` triple: `J² = (1/4) h² + (1/2)(ef + fe)`. -/
noncomputable def spinCasimir : Module.End K (MvPolynomial (Fin 2) K) :=
  (4 : K)⁻¹ • (spinH * spinH) + (2 : K)⁻¹ • (spinE * spinF + spinF * spinE)

/-- The Euler (total degree) operator `d = X 0 ∂/∂X 0 + X 1 ∂/∂X 1`. -/
noncomputable def spinD : Module.End K (MvPolynomial (Fin 2) K) :=
  LinearMap.mulLeft K (MvPolynomial.X 0) ∘ₗ
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 :
        MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)
    + LinearMap.mulLeft K (MvPolynomial.X 1) ∘ₗ
      (MvPolynomial.pderiv (R := K) (σ := Fin 2) 1 :
        MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K)

lemma spinE_apply (p : MvPolynomial (Fin 2) K) :
    spinE p = MvPolynomial.X 0 * MvPolynomial.pderiv 1 p := by
  simp [spinE]

lemma spinF_apply (p : MvPolynomial (Fin 2) K) :
    spinF p = MvPolynomial.X 1 * MvPolynomial.pderiv 0 p := by
  simp [spinF]

lemma spinH_apply (p : MvPolynomial (Fin 2) K) :
    spinH p = MvPolynomial.X 0 * MvPolynomial.pderiv 0 p
      - MvPolynomial.X 1 * MvPolynomial.pderiv 1 p := by
  simp [spinH]

lemma spinD_apply (p : MvPolynomial (Fin 2) K) :
    spinD p = MvPolynomial.X 0 * MvPolynomial.pderiv 0 p
      + MvPolynomial.X 1 * MvPolynomial.pderiv 1 p := by
  simp [spinD]

lemma spinH_spinH_apply (p : MvPolynomial (Fin 2) K) :
    spinH (spinH p) =
      MvPolynomial.X 0 * MvPolynomial.pderiv 0 p
      + MvPolynomial.X 1 * MvPolynomial.pderiv 1 p
      + MvPolynomial.X 0 ^ 2 * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)
      + MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p)
      - 2 * MvPolynomial.X 0 * MvPolynomial.X 1 *
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) := by
  have hcomm := pderiv_comm_poly (R := K) 1 0 p
  simp only [spinH_apply, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hcomm]
  ring

lemma spinE_spinF_apply (p : MvPolynomial (Fin 2) K) :
    spinE (spinF p) = MvPolynomial.X 0 * MvPolynomial.pderiv 0 p
      + MvPolynomial.X 0 * MvPolynomial.X 1 *
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) := by
  rw [spinF_apply, spinE_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    one_mul, pderiv_comm_poly 1 0 p]
  ring

lemma spinF_spinE_apply (p : MvPolynomial (Fin 2) K) :
    spinF (spinE p) = MvPolynomial.X 1 * MvPolynomial.pderiv 1 p
      + MvPolynomial.X 0 * MvPolynomial.X 1 *
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) := by
  rw [spinE_apply, spinF_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    one_mul]
  ring

lemma spinD_spinD_apply (p : MvPolynomial (Fin 2) K) :
    spinD (spinD p) =
      MvPolynomial.X 0 * MvPolynomial.pderiv 0 p
      + MvPolynomial.X 1 * MvPolynomial.pderiv 1 p
      + MvPolynomial.X 0 ^ 2 * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)
      + MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p)
      + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 *
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) := by
  have hcomm := pderiv_comm_poly (R := K) 1 0 p
  simp only [spinD_apply, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hcomm]
  ring

lemma spinCasimir_eq [CharZero K] (p : MvPolynomial (Fin 2) K) :
    spinCasimir p = (4 : K)⁻¹ • spinD (spinD p) + (2 : K)⁻¹ • spinD p := by
  have h2 : (2 : K)⁻¹ = 2 * (4 : K)⁻¹ := by
    have h4 : (4 : K) ≠ 0 := by norm_num
    field_simp
    ring
  have hC2 : (MvPolynomial.C (2 : K) : MvPolynomial (Fin 2) K) = 2 := by
    simpa using MvPolynomial.C_eq_coe_nat (σ := Fin 2) (R := K) 2
  have hC2inv : (MvPolynomial.C ((2 : K)⁻¹) : MvPolynomial (Fin 2) K)
      = 2 * MvPolynomial.C ((4 : K)⁻¹) := by
    rw [h2, MvPolynomial.C_mul, hC2]
  simp only [spinCasimir, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply]
  rw [spinH_spinH_apply, spinE_spinF_apply, spinF_spinE_apply, spinD_spinD_apply,
    spinD_apply]
  simp only [MvPolynomial.smul_eq_C_mul]
  rw [hC2inv]
  ring

lemma spinD_monomial (d : Fin 2 →₀ ℕ) (c : K) :
    spinD (MvPolynomial.monomial d c) = (d.degree : K) • MvPolynomial.monomial d c := by
  rw [spinD_apply, MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.X_mul_pderiv_monomial]
  simp only [← Nat.cast_smul_eq_nsmul (R := K)]
  rw [degree_finsupp_fin2, Nat.cast_add, add_smul]

lemma spinD_spinD_monomial (d : Fin 2 →₀ ℕ) (c : K) :
    spinD (spinD (MvPolynomial.monomial d c)) =
      ((d.degree : K) * (d.degree : K)) • MvPolynomial.monomial d c := by
  rw [spinD_monomial, map_smul, spinD_monomial, smul_smul]

lemma spinCasimir_monomial [CharZero K] (d : Fin 2 →₀ ℕ) (c : K) :
    spinCasimir (MvPolynomial.monomial d c) =
      (((d.degree : K) * ((d.degree : K) + 2)) / 4) • MvPolynomial.monomial d c := by
  rw [spinCasimir_eq, spinD_spinD_monomial, spinD_monomial]
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

/-- The highest-weight vector `X 0 ^ j` has `h`-eigenvalue `j`. -/
theorem spinH_X0_pow (j : ℕ) :
    spinH (MvPolynomial.X (R := K) 0 ^ j) = (j : K) • MvPolynomial.X (R := K) 0 ^ j := by
  rw [spinH_apply]
  have h1 : MvPolynomial.pderiv (R := K) (σ := Fin 2) 1
      (MvPolynomial.X (R := K) 0 ^ j) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.pderiv_monomial]
    simp
  have h0 : MvPolynomial.X (R := K) 0 *
      MvPolynomial.pderiv (R := K) (σ := Fin 2) 0
        (MvPolynomial.X (R := K) 0 ^ j) =
        (j : K) • MvPolynomial.X (R := K) 0 ^ j := by
    rw [MvPolynomial.X_pow_eq_monomial]
    rw [MvPolynomial.X_mul_pderiv_monomial]
    simp only [Finsupp.single_eq_same]
    rw [← Nat.cast_smul_eq_nsmul (R := K)]
  rw [h1, mul_zero, sub_zero, h0]

/-- The highest-weight vector `X 0 ^ j` is annihilated by `e`. -/
theorem spinE_X0_pow (j : ℕ) : spinE (MvPolynomial.X (R := K) 0 ^ j) = 0 := by
  rw [spinE_apply]
  have h1 : MvPolynomial.pderiv (R := K) (σ := Fin 2) 1
      (MvPolynomial.X (R := K) 0 ^ j) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.pderiv_monomial]
    simp
  rw [h1, mul_zero]

/-- **The Casimir eigenvalue on the spin-`j` space**: `J² = j(j+2)/4` (which is `d(d+2)/4`
with the level `d = 2j`). -/
theorem spinCasimir_apply [CharZero K] (j : ℕ) {p : MvPolynomial (Fin 2) K}
    (hp : p ∈ spinSpace K j) :
    spinCasimir p = (((j : K) * ((j : K) + 2)) / 4) • p := by
  rw [mem_spinSpace] at hp
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  have hterm : ∀ d ∈ p.support,
      spinCasimir (MvPolynomial.monomial d (p.coeff d)) =
        (((j : K) * ((j : K) + 2)) / 4) • MvPolynomial.monomial d (p.coeff d) := by
    intro d hd
    rw [spinCasimir_monomial]
    have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hp hne
    have hsum : d 0 + d 1 = j := by
      have h := hw
      rw [Finsupp.weight_eq_sum] at h
      simpa [Fin.sum_univ_two] using h
    rw [degree_finsupp_fin2, hsum]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
  congr 1
  exact (MvPolynomial.as_sum p).symm

/-! ### The weight-string basis of the spin-`j` space -/

/-- The weight-string vectors of the spin-`j` space: `f^i (X 0 ^ j)`, where `f = spinF`
lowers the weight. -/
noncomputable def spinWeight (K : Type*) [Field K] (j i : ℕ) : MvPolynomial (Fin 2) K :=
  (spinF (K := K) ^ i) (MvPolynomial.X 0 ^ j)

/-- `pderiv 0 (X 0 ^ a) = a • X 0 ^ (a - 1)`. -/
lemma pderiv_X0_pow (a : ℕ) :
    MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 (MvPolynomial.X 0 ^ a)
      = (a : K) • MvPolynomial.X 0 ^ (a - 1) := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_eq_coe_nat]

/-- `pderiv 0 (X 1 ^ b) = 0`. -/
lemma pderiv_0_X1_pow (b : ℕ) :
    MvPolynomial.pderiv (R := K) (σ := Fin 2) 0 (MvPolynomial.X 1 ^ b) = 0 := by
  rw [MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]

/-- The lowering operator on monomials of the form `X 0 ^ a * X 1 ^ b`. -/
lemma spinF_X0_pow_mul_X1_pow (a b : ℕ) :
    spinF (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K)
      = (a : K) • (MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (b + 1)) := by
  rw [spinF_apply, MvPolynomial.pderiv_mul, pderiv_X0_pow, pderiv_0_X1_pow,
    mul_zero, add_zero]
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, pow_succ]
  ring

/-- `X 0 ^ a * X 1 ^ b` is the monomial with exponent `single 0 a + single 1 b`. -/
lemma X0_pow_mul_X1_pow_eq_monomial (a b : ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K)
      = MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial]
  simp

/-- The explicit form: `f^i (X 0 ^ j) = (j.descFactorial i) • X 0 ^ (j - i) * X 1 ^ i`. -/
theorem spinWeight_eq [CharZero K] {j i : ℕ} (hi : i ≤ j) :
    spinWeight K j i
      = (Nat.descFactorial j i : K) • (MvPolynomial.X 0 ^ (j - i) * MvPolynomial.X 1 ^ i) := by
  induction i with
  | zero => simp [spinWeight]
  | succ i ih =>
    have hi' : i ≤ j := Nat.le_of_succ_le hi
    have hstep : spinWeight K j (i + 1) = spinF (spinWeight K j i) := by
      simp [spinWeight, pow_succ', Module.End.mul_apply]
    rw [hstep, ih hi', map_smul, spinF_X0_pow_mul_X1_pow, smul_smul]
    have hexp : j - i - 1 = j - (i + 1) := by omega
    rw [hexp]
    congr 1
    rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]

/-- The weight vectors lie in the spin-`j` space. -/
lemma spinWeight_mem (j i : ℕ) : spinWeight K j i ∈ spinSpace K j := by
  induction i with
  | zero =>
    simp only [spinWeight, pow_zero, Module.End.one_apply]
    rw [mem_spinSpace]
    exact MvPolynomial.isHomogeneous_X_pow 0 j
  | succ i ih =>
    have hstep : spinWeight K j (i + 1) = spinF (spinWeight K j i) := by
      simp [spinWeight, pow_succ', Module.End.mul_apply]
    rw [hstep]
    exact spinF_mem j ih

/-- The weight string is linearly independent. -/
theorem spinWeight_linearIndependent [CharZero K] (j : ℕ) :
    LinearIndependent K (fun i : Fin (j + 1) => spinWeight K j i) := by
  classical
  let e : Fin (j + 1) → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 (j - (i : ℕ)) + Finsupp.single 1 (i : ℕ)
  have he_inj : Function.Injective e := by
    intro i i' h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp [e] at h1
    exact Fin.ext h1
  have h_li_mono :
      LinearIndependent K (fun i : Fin (j + 1) =>
        MvPolynomial.monomial (e i) (1 : K)) := by
    have hbasis :
        LinearIndependent K (fun s : Fin 2 →₀ ℕ => MvPolynomial.monomial s (1 : K)) := by
      simpa using (MvPolynomial.basisMonomials (Fin 2) K).linearIndependent
    exact hbasis.comp e he_inj
  let c : Fin (j + 1) → K := fun i => (Nat.descFactorial j (i : ℕ) : K)
  have hc : ∀ i : Fin (j + 1), c i ≠ 0 := by
    intro i
    have hi : (i : ℕ) ≤ j := by omega
    have hpos : 0 < Nat.descFactorial j (i : ℕ) := Nat.descFactorial_pos.mpr hi
    have hne : Nat.descFactorial j (i : ℕ) ≠ 0 := hpos.ne'
    dsimp only [c]
    exact_mod_cast hne
  let u : Fin (j + 1) → Kˣ := fun i => Units.mk0 (c i) (hc i)
  have hfun : (fun i : Fin (j + 1) => spinWeight K j i)
      = u • (fun i : Fin (j + 1) => MvPolynomial.monomial (e i) (1 : K)) := by
    funext i
    rw [Pi.smul_apply']
    have hi : (i : ℕ) ≤ j := by omega
    rw [spinWeight_eq hi, X0_pow_mul_X1_pow_eq_monomial]
    simp only [u, c, e, Units.smul_def, Units.val_mk0]
  rw [hfun]
  exact h_li_mono.units_smul u

/-- The weight string spans the spin-`j` space. -/
theorem spinWeight_span [CharZero K] (j : ℕ) :
    Submodule.span K (Set.range (fun i : Fin (j + 1) => spinWeight K j i)) = spinSpace K j := by
  classical
  have hmono : ∀ d : Fin 2 →₀ ℕ, d.degree = j →
      MvPolynomial.monomial d (1 : K) ∈
        Submodule.span K (Set.range (fun i : Fin (j + 1) => spinWeight K j i)) := by
    intro d hd
    let i : ℕ := d 1
    have hi : i ≤ j := by
      have h := degree_finsupp_fin2 d
      omega
    have hd_eq' : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext k
      fin_cases k <;> simp
    have h0 : d 0 = j - i := by
      have h := hd
      rw [degree_finsupp_fin2] at h
      show d 0 = j - d 1
      omega
    have hd_eq : d = Finsupp.single 0 (j - i) + Finsupp.single 1 i := by
      rw [hd_eq', h0]
    have hsw : spinWeight K j i
        = (Nat.descFactorial j i : K) •
            MvPolynomial.monomial (Finsupp.single 0 (j - i) + Finsupp.single 1 i) 1 := by
      rw [spinWeight_eq hi, X0_pow_mul_X1_pow_eq_monomial]
    have hc : (Nat.descFactorial j i : K) ≠ 0 := by
      have hpos : 0 < Nat.descFactorial j i := Nat.descFactorial_pos.mpr hi
      have hne : Nat.descFactorial j i ≠ 0 := hpos.ne'
      exact_mod_cast hne
    let iF : Fin (j + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hmem : spinWeight K j (iF : ℕ) ∈
        Submodule.span K (Set.range (fun i : Fin (j + 1) => spinWeight K j i)) :=
      Submodule.subset_span ⟨iF, rfl⟩
    have hEq : MvPolynomial.monomial d (1 : K)
        = (Nat.descFactorial j i : K)⁻¹ • spinWeight K j (iF : ℕ) := by
      rw [hd_eq, show (iF : ℕ) = i from rfl, hsw, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    rw [hEq]
    exact Submodule.smul_mem _ _ hmem
  have hle : Submodule.span K (Set.range (fun i : Fin (j + 1) => spinWeight K j i))
      ≤ spinSpace K j := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact spinWeight_mem j i
  have hge : spinSpace K j
      ≤ Submodule.span K (Set.range (fun i : Fin (j + 1) => spinWeight K j i)) := by
    intro p hp
    rw [mem_spinSpace] at hp
    rw [MvPolynomial.as_sum p]
    have hterm : ∀ d ∈ p.support,
        MvPolynomial.monomial d (p.coeff d) ∈
          Submodule.span K (Set.range (fun i : Fin (j + 1) => spinWeight K j i)) := by
      intro d hdmem
      have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hdmem
      have hdeg : d.degree = j := by
        have h := hp hne
        rw [Finsupp.weight_eq_sum] at h
        rw [degree_finsupp_fin2]
        simpa [Fin.sum_univ_two] using h
      have hc : MvPolynomial.monomial d (p.coeff d)
          = (p.coeff d) • MvPolynomial.monomial d (1 : K) := by
        rw [MvPolynomial.smul_monomial]
        simp
      rw [hc]
      exact Submodule.smul_mem _ _ (hmono d hdeg)
    exact Submodule.sum_mem _ hterm
  exact le_antisymm hle hge

/-- The weight-string basis of the spin-`j` space. -/
noncomputable def spinWeightBasis [CharZero K] (j : ℕ) :
    Module.Basis (Fin (j + 1)) K (spinSpace K j) :=
  let v : Fin (j + 1) → spinSpace K j :=
    Set.codRestrict (fun i : Fin (j + 1) => spinWeight K j i) (spinSpace K j)
      (fun i => spinWeight_mem j i)
  have hli : LinearIndependent K v :=
    (spinWeight_linearIndependent (K := K) j).codRestrict (spinSpace K j)
      (fun i => spinWeight_mem j i)
  have htop : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_span]
    intro p hp
    have hmap : spinSpace K j ≤ p.map (spinSpace K j).subtype := by
      have hspan :
          Submodule.span K (Set.range (fun i : Fin (j + 1) => spinWeight K j i)) ≤
            p.map (spinSpace K j).subtype := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_map_of_mem (hp ⟨i, rfl⟩)
      exact (spinWeight_span (K := K) j).symm.le.trans hspan
    have hx : (x : MvPolynomial (Fin 2) K) ∈ p.map (spinSpace K j).subtype := hmap x.2
    rw [Submodule.mem_map] at hx
    obtain ⟨z, hz, hzeq⟩ := hx
    have hzx : z = x := Subtype.ext hzeq
    exact hzx ▸ hz
  Module.Basis.mk hli (by rw [htop])

@[simp]
theorem spinWeightBasis_apply [CharZero K] (j : ℕ) (i : Fin (j + 1)) :
    spinWeightBasis (K := K) j i = ⟨spinWeight K j i, spinWeight_mem j i⟩ := by
  rw [spinWeightBasis, Module.Basis.mk_apply]
  rfl

@[simp]
theorem spinWeightBasis_apply_coe [CharZero K] (j : ℕ) (i : Fin (j + 1)) :
    (spinWeightBasis (K := K) j i : MvPolynomial (Fin 2) K) = spinWeight K j i := by
  simp [spinWeightBasis_apply]

end YangMills
