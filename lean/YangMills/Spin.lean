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

end YangMills
