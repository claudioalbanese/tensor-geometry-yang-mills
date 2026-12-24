import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGSecond
import YangMills.CGDecomp
import YangMills.CGDet

/-! # YangMills.CGThird

The third Clebsch–Gordan summand: the `tensorF`-string through `nextHigh₂` of
`YangMills.CGDet` is an `sl₂`-submodule of `V_j ⊗ V_k` isomorphic to
`V_{j+k-4}`.

## Main results

* `YangMills.tensorF_pow_nextHigh₂_eq_zero`: the `tensorF`-string through `nextHigh₂`
  vanishes one step past its length.
* `YangMills.cgMap₃`: the third Clebsch–Gordan map `V_{j+k-4} → V_j ⊗ V_k`.
* `YangMills.cgMap₃_spinWeight`, `YangMills.cgMap₃_high`: its values on the weight-string
  basis and on the highest-weight vector.
* `YangMills.cgMap₃_spinF`, `YangMills.cgMap₃_spinH`, `YangMills.cgMap₃_spinE`:
  equivariance of the third map.
* `YangMills.linearIndependent_tensorF_nextHigh₂`, `YangMills.cgMap₃_injective`:
  the string is linearly independent and the third map is injective.
* `YangMills.mulTensor_cgMap₃`, `YangMills.disjoint_range_cgMap_cgMap₃`: the third summand
  is disjoint from the first.
* `YangMills.finrank_range_sup₃`: dimension count of the sum of the first and third summands.
-/

namespace YangMills

open scoped TensorProduct
open Finset

variable {K : Type*} [Field K]

/-! ### Binomial and factorial helpers -/

private lemma choose_fact_mul_fact_eq {n t : ℕ} (ht : t ≤ n) :
    (n.choose t : K) * (Nat.factorial t : K) * (Nat.factorial (n - t) : K)
      = (Nat.factorial n : K) := by
  calc (n.choose t : K) * (Nat.factorial t : K) * (Nat.factorial (n - t) : K)
      = ((n.choose t * Nat.factorial t * Nat.factorial (n - t) : ℕ) : K) := by
        push_cast
        ring
    _ = (Nat.factorial n : K) := by
        rw [Nat.choose_mul_factorial_mul_factorial ht]

private lemma descFactorial_pred_self (m : ℕ) (hm : 1 ≤ m) :
    Nat.descFactorial m (m - 1) = Nat.factorial m := by
  have h := Nat.descFactorial_succ m (m - 1)
  rw [show m - 1 + 1 = m by omega, Nat.descFactorial_self,
    show m - (m - 1) = 1 by omega, one_mul] at h
  exact h.symm

private lemma choose_fact_fact_succ {n t a : ℕ} (ht : t ≤ n)
    (ha : n - t = a) :
    (n.choose t : K) * (Nat.factorial t : K) * (Nat.factorial (a + 1) : K)
      = (Nat.factorial n : K) * ((a + 1 : ℕ) : K) := by
  have hchoose := choose_fact_mul_fact_eq (K := K) ht
  rw [ha] at hchoose
  have hfact : Nat.factorial (a + 1) = (a + 1) * Nat.factorial a :=
    Nat.factorial_succ a
  calc (n.choose t : K) * (Nat.factorial t : K) * (Nat.factorial (a + 1) : K)
      = ((n.choose t : K) * (Nat.factorial t : K) * (Nat.factorial a : K)) *
          ((a + 1 : ℕ) : K) := by
        rw [hfact]
        push_cast
        ring
    _ = (Nat.factorial n : K) * ((a + 1 : ℕ) : K) := by rw [hchoose]

/-! ### The scalar coefficients of the three terms of `nextHigh₂` -/

private lemma coefA0 (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ((j + k - 3).choose j : K) * (Nat.factorial j : K) * (Nat.factorial (k - 2) : K)
      = (Nat.factorial (j + k - 3) : K) * ((k - 2 : ℕ) : K) := by
  rcases Nat.lt_or_ge k 3 with hklt | hkge
  · have hk2 : k = 2 := by omega
    subst hk2
    have hz : (j + 2 - 3).choose j = 0 :=
      Nat.choose_eq_zero_of_lt (by omega : j + 2 - 3 < j)
    rw [hz]
    simp
  · have hsub : j + k - 3 - j = k - 3 := by omega
    have hchoose := choose_fact_fact_succ (K := K) (n := j + k - 3) (t := j)
      (a := k - 3) (by omega) hsub
    rwa [show k - 3 + 1 = k - 2 by omega] at hchoose

private lemma coefA1 (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ((j + k - 3).choose (j - 1) : K) * (Nat.factorial (j - 1) : K) *
        (Nat.factorial (k - 1) : K)
      = (Nat.factorial (j + k - 3) : K) * ((k - 1 : ℕ) : K) := by
  have hsub : j + k - 3 - (j - 1) = k - 2 := by omega
  have hchoose := choose_fact_fact_succ (K := K) (n := j + k - 3) (t := j - 1)
    (a := k - 2) (by omega) hsub
  rwa [show k - 2 + 1 = k - 1 by omega] at hchoose

private lemma coefA2 (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ((j + k - 3).choose (j - 2) : K) * (Nat.factorial (j - 2) : K) *
        (Nat.factorial k : K)
      = (Nat.factorial (j + k - 3) : K) * ((k : ℕ) : K) := by
  have hsub : j + k - 3 - (j - 2) = k - 1 := by omega
  have hchoose := choose_fact_fact_succ (K := K) (n := j + k - 3) (t := j - 2)
    (a := k - 1) (by omega) hsub
  rwa [show k - 1 + 1 = k by omega] at hchoose

private lemma coefB0 (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ((j + k - 3).choose (j - 1) : K) * (Nat.factorial j : K) *
        (Nat.factorial (k - 2) : K)
      = (Nat.factorial (j + k - 3) : K) * ((j : ℕ) : K) := by
  have hsub : j + k - 3 - (j - 1) = k - 2 := by omega
  have hchoose := choose_fact_mul_fact_eq (K := K) (n := j + k - 3) (t := j - 1)
    (by omega)
  rw [hsub] at hchoose
  have hfact : Nat.factorial j = j * Nat.factorial (j - 1) := by
    have h := Nat.factorial_succ (j - 1)
    simpa [show (j - 1) + 1 = j by omega] using h
  calc ((j + k - 3).choose (j - 1) : K) * (Nat.factorial j : K) *
        (Nat.factorial (k - 2) : K)
      = (((j + k - 3).choose (j - 1) : K) * (Nat.factorial (j - 1) : K) *
          (Nat.factorial (k - 2) : K)) * ((j : ℕ) : K) := by
        rw [hfact]
        push_cast
        ring
    _ = (Nat.factorial (j + k - 3) : K) * ((j : ℕ) : K) := by rw [hchoose]

private lemma coefB1 (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ((j + k - 3).choose (j - 2) : K) * (Nat.factorial (j - 1) : K) *
        (Nat.factorial (k - 1) : K)
      = (Nat.factorial (j + k - 3) : K) * ((j - 1 : ℕ) : K) := by
  have hsub : j + k - 3 - (j - 2) = k - 1 := by omega
  have hchoose := choose_fact_mul_fact_eq (K := K) (n := j + k - 3) (t := j - 2)
    (by omega)
  rw [hsub] at hchoose
  have hfact : Nat.factorial (j - 1) = (j - 1) * Nat.factorial (j - 2) := by
    have h := Nat.factorial_succ (j - 2)
    simpa [show (j - 2) + 1 = j - 1 by omega] using h
  calc ((j + k - 3).choose (j - 2) : K) * (Nat.factorial (j - 1) : K) *
        (Nat.factorial (k - 1) : K)
      = (((j + k - 3).choose (j - 2) : K) * (Nat.factorial (j - 2) : K) *
          (Nat.factorial (k - 1) : K)) * ((j - 1 : ℕ) : K) := by
        rw [hfact]
        push_cast
        ring
    _ = (Nat.factorial (j + k - 3) : K) * ((j - 1 : ℕ) : K) := by rw [hchoose]

private lemma coefB2 (j k : ℕ) (hj : 3 ≤ j) (hk : 2 ≤ k) :
    ((j + k - 3).choose (j - 3) : K) * (Nat.factorial (j - 2) : K) *
        (Nat.factorial k : K)
      = (Nat.factorial (j + k - 3) : K) * ((j - 2 : ℕ) : K) := by
  have hsub : j + k - 3 - (j - 3) = k := by omega
  have hchoose := choose_fact_mul_fact_eq (K := K) (n := j + k - 3) (t := j - 3)
    (by omega)
  rw [hsub] at hchoose
  have hfact : Nat.factorial (j - 2) = (j - 2) * Nat.factorial (j - 3) := by
    have h := Nat.factorial_succ (j - 3)
    simpa [show (j - 3) + 1 = j - 2 by omega] using h
  calc ((j + k - 3).choose (j - 3) : K) * (Nat.factorial (j - 2) : K) *
        (Nat.factorial k : K)
      = (((j + k - 3).choose (j - 3) : K) * (Nat.factorial (j - 3) : K) *
          (Nat.factorial k : K)) * ((j - 2 : ℕ) : K) := by
        rw [hfact]
        push_cast
        ring
    _ = (Nat.factorial (j + k - 3) : K) * ((j - 2 : ℕ) : K) := by rw [hchoose]

/-! ### Extracting two surviving terms from a binomial sum -/

private lemma sum_range_two {M : Type*} [AddCommMonoid M] {n lo hi : ℕ} {F : ℕ → M}
    (hlo : lo ≤ n) (hne : lo ≠ hi)
    (hzero : ∀ a ∈ Finset.range (n + 1), a ≠ lo → a ≠ hi → F a = 0)
    (hhi : hi ≤ n ∨ F hi = 0) :
    ∑ a ∈ Finset.range (n + 1), F a = F lo + F hi := by
  classical
  by_cases hle : hi ≤ n
  · have hsub : ({lo, hi} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
    have h := Finset.sum_subset hsub (fun a ha hna => by
      apply hzero a ha
      · intro h; exact hna (by simp [h])
      · intro h; exact hna (by simp [h]))
    rw [Finset.sum_pair hne] at h
    exact h.symm
  · have hz : F hi = 0 := by
      rcases hhi with h | h
      · exact absurd h hle
      · exact h
    have hnot : n < hi := by omega
    have hlot : lo ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h := Finset.sum_eq_single (s := Finset.range (n + 1)) lo
      (fun a ha hne_a => hzero a ha hne_a (by
        intro h_eq
        have ha' := Finset.mem_range.mp ha
        omega))
      (fun hmem => absurd hlot hmem)
    rw [h, hz, add_zero]

/-! ### The `tensorF`-string through a binomial-shaped pure tensor -/

private lemma tensorF_pow_shape (j k r : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) (hr : r ≤ 2)
    (hrj : r ≤ j - 1) :
    ((tensorF (K := K)) ^ (j + k - 3))
        ((MvPolynomial.X 0 ^ (j - r) * MvPolynomial.X 1 ^ r : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ (k - 2 + r) * MvPolynomial.X 1 ^ (2 - r)))
      = (((j + k - 3).choose (j - r) : K) * (Nat.factorial (j - r) : K) *
          (Nat.factorial (k - 2 + r) : K)) •
          ((MvPolynomial.X 1 ^ j) ⊗ₜ[K]
            (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1)))
        + (((j + k - 3).choose (j - 1 - r) : K) * (Nat.factorial (j - r) : K) *
          (Nat.factorial (k - 2 + r) : K)) •
          ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ (j - 1)) ⊗ₜ[K]
            (MvPolynomial.X 1 ^ k)) := by
  rw [tensorF_pow_tmul]
  let F : ℕ → TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    fun a => ((j + k - 3).choose a : K) •
      ((((spinF (K := K)) ^ a)
          (MvPolynomial.X 0 ^ (j - r) * MvPolynomial.X 1 ^ r : MvPolynomial (Fin 2) K)) ⊗ₜ[K]
        (((spinF (K := K)) ^ (j + k - 3 - a))
          (MvPolynomial.X 0 ^ (k - 2 + r) * MvPolynomial.X 1 ^ (2 - r) :
            MvPolynomial (Fin 2) K)))
  change (∑ a ∈ Finset.range (j + k - 3 + 1), F a) = _
  rw [sum_range_two (n := j + k - 3) (lo := j - 1 - r) (hi := j - r) (F := F)
    (by omega) (by omega) ?_ ?_]
  · have hFlo : F (j - 1 - r) =
        (((j + k - 3).choose (j - 1 - r) : K) * (Nat.factorial (j - r) : K) *
            (Nat.factorial (k - 2 + r) : K)) •
          ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ (j - 1)) ⊗ₜ[K]
            (MvPolynomial.X 1 ^ k)) := by
      dsimp only [F]
      have hx : ((spinF (K := K)) ^ (j - 1 - r))
          (MvPolynomial.X 0 ^ (j - r) * MvPolynomial.X 1 ^ r : MvPolynomial (Fin 2) K)
          = (Nat.factorial (j - r) : K) •
            (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (j - 1)) := by
        have hpred : Nat.descFactorial (j - r) (j - 1 - r) = Nat.factorial (j - r) := by
          rw [show j - 1 - r = (j - r) - 1 by omega]
          exact descFactorial_pred_self (j - r) (by omega)
        have h := spinF_pow_X0_pow_mul_X1_pow (K := K) (j - r) r (j - 1 - r) (by omega)
        rw [hpred, show j - r - (j - 1 - r) = 1 by omega,
          show r + (j - 1 - r) = j - 1 by omega, pow_one] at h
        exact h
      have hy : ((spinF (K := K)) ^ (j + k - 3 - (j - 1 - r)))
          (MvPolynomial.X 0 ^ (k - 2 + r) * MvPolynomial.X 1 ^ (2 - r) :
            MvPolynomial (Fin 2) K)
          = (Nat.factorial (k - 2 + r) : K) • (MvPolynomial.X 1 ^ k) := by
        have hdesc : Nat.descFactorial (k - 2 + r) (j + k - 3 - (j - 1 - r)) =
            Nat.factorial (k - 2 + r) := by
          rw [show j + k - 3 - (j - 1 - r) = k - 2 + r by omega]
          exact Nat.descFactorial_self _
        have h := spinF_pow_X0_pow_mul_X1_pow (K := K) (k - 2 + r) (2 - r)
          (j + k - 3 - (j - 1 - r)) (by omega)
        rw [hdesc, show k - 2 + r - (j + k - 3 - (j - 1 - r)) = 0 by omega,
          show 2 - r + (j + k - 3 - (j - 1 - r)) = k by omega, pow_zero] at h
        simpa using h
      rw [hx, hy]
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      congr 1
      ring
    have hFhi : F (j - r) =
        (((j + k - 3).choose (j - r) : K) * (Nat.factorial (j - r) : K) *
            (Nat.factorial (k - 2 + r) : K)) •
          ((MvPolynomial.X 1 ^ j) ⊗ₜ[K]
            (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1))) := by
      by_cases hle : j - r ≤ j + k - 3
      · dsimp only [F]
        have hx : ((spinF (K := K)) ^ (j - r))
            (MvPolynomial.X 0 ^ (j - r) * MvPolynomial.X 1 ^ r : MvPolynomial (Fin 2) K)
            = (Nat.factorial (j - r) : K) • (MvPolynomial.X 1 ^ j) := by
          have h := spinF_pow_X0_pow_mul_X1_pow (K := K) (j - r) r (j - r) (le_refl _)
          rw [Nat.descFactorial_self, show j - r - (j - r) = 0 by omega,
            show r + (j - r) = j by omega, pow_zero] at h
          simpa using h
        have hy : ((spinF (K := K)) ^ (j + k - 3 - (j - r)))
            (MvPolynomial.X 0 ^ (k - 2 + r) * MvPolynomial.X 1 ^ (2 - r) :
              MvPolynomial (Fin 2) K)
            = (Nat.factorial (k - 2 + r) : K) •
              (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1)) := by
          have hpred2 : Nat.descFactorial (k - 2 + r) (j + k - 3 - (j - r)) =
              Nat.factorial (k - 2 + r) := by
            rw [show j + k - 3 - (j - r) = (k - 2 + r) - 1 by omega]
            exact descFactorial_pred_self (k - 2 + r) (by omega)
          have h := spinF_pow_X0_pow_mul_X1_pow (K := K) (k - 2 + r) (2 - r)
            (j + k - 3 - (j - r)) (by omega)
          rw [hpred2, show k - 2 + r - (j + k - 3 - (j - r)) = 1 by omega,
            show 2 - r + (j + k - 3 - (j - r)) = k - 1 by omega, pow_one] at h
          exact h
        rw [hx, hy]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
        congr 1
        ring
      · have hlt : j + k - 3 < j - r := by omega
        have hz : (j + k - 3).choose (j - r) = 0 := Nat.choose_eq_zero_of_lt hlt
        dsimp only [F]
        rw [hz]
        simp
    rw [hFlo, hFhi]
    exact add_comm _ _
  · intro a ha hlo_ne hhi_ne
    rw [Finset.mem_range] at ha
    dsimp only [F]
    by_cases hlt : a < j - 1 - r
    · have hgt : k - 2 + r < j + k - 3 - a := by omega
      have hy := spinF_pow_X0_pow_mul_X1_pow_eq_zero (K := K) (k - 2 + r) (2 - r)
        (j + k - 3 - a) hgt
      rw [hy, TensorProduct.tmul_zero, smul_zero]
    · have hgt : j - r < a := by omega
      have hx := spinF_pow_X0_pow_mul_X1_pow_eq_zero (K := K) (j - r) r a hgt
      rw [hx, TensorProduct.zero_tmul, smul_zero]
  · by_cases hle : j - r ≤ j + k - 3
    · exact Or.inl hle
    · right
      have hlt : j + k - 3 < j - r := by omega
      dsimp only [F]
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp

/-! ### The special term `X 1 ^ 2 ⊗ X 0 ^ k` -/

private lemma tensorF_pow_X1_sq_tmul (m k : ℕ) :
    ((tensorF (K := K)) ^ m)
        ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
      = (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (((spinF (K := K)) ^ m) (MvPolynomial.X 0 ^ k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf : spinF (K := K) (MvPolynomial.X 1 ^ 2) = 0 := by
      have h := spinF_X0_pow_mul_X1_pow (K := K) 0 2
      simpa using h
    have hstep : ((tensorF (K := K)) ^ (m + 1))
        ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
        = tensorF (K := K) (((tensorF (K := K)) ^ m)
            ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))) := by
      rw [show (tensorF (K := K)) ^ (m + 1)
          = (tensorF (K := K)) * (tensorF (K := K)) ^ m from pow_succ' _ m,
        Module.End.mul_apply]
    have hR : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          ((spinF (K := K)) ^ (m + 1)) (MvPolynomial.X 0 ^ k)
        = (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (spinF (K := K) (((spinF (K := K)) ^ m) (MvPolynomial.X 0 ^ k))) := by
      rw [show (spinF (K := K)) ^ (m + 1)
          = (spinF (K := K)) * (spinF (K := K)) ^ m from pow_succ' _ m,
        Module.End.mul_apply]
    rw [hstep, ih, tensorF_tmul, hf, TensorProduct.zero_tmul, zero_add, hR]

private lemma tensorF_pow_X1_sq_tmul_apply (k : ℕ) (hk : 2 ≤ k) :
    ((tensorF (K := K)) ^ (k - 1))
        ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K] (MvPolynomial.X 0 ^ k))
      = (Nat.factorial k : K) •
          ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
            (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1))) := by
  rw [tensorF_pow_X1_sq_tmul]
  have h := spinF_pow_X0_pow_mul_X1_pow (K := K) k 0 (k - 1) (by omega)
  rw [descFactorial_pred_self k (by omega)] at h
  rw [show k - (k - 1) = 1 by omega, show (0 : ℕ) + (k - 1) = k - 1 by omega,
    pow_one] at h
  simp only [pow_zero, mul_one] at h
  rw [h, TensorProduct.tmul_smul]

/-! ### Vanishing of the `tensorF`-string through `nextHigh₂` -/

/-- the string of `nextHigh₂` vanishes one step past its length: needed for `cgMap₃_spinF`. -/
theorem tensorF_pow_nextHigh₂_eq_zero (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ((tensorF (K := K)) ^ (j + k - 3)) (nextHigh₂ K j k) = 0 := by
  have hA : ((tensorF (K := K)) ^ (j + k - 3))
      ((MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 2) * MvPolynomial.X 1 ^ 2))
      = (((j + k - 3).choose j : K) * (Nat.factorial j : K) *
            (Nat.factorial (k - 2) : K)) •
          ((MvPolynomial.X 1 ^ j) ⊗ₜ[K]
            (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1)))
        + (((j + k - 3).choose (j - 1) : K) * (Nat.factorial j : K) *
            (Nat.factorial (k - 2) : K)) •
          ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ (j - 1)) ⊗ₜ[K]
            (MvPolynomial.X 1 ^ k)) := by
    have h := tensorF_pow_shape (K := K) j k 0 hj hk (by omega) (by omega)
    simpa using h
  have hB : ((tensorF (K := K)) ^ (j + k - 3))
      ((MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
        (MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1))
      = (((j + k - 3).choose (j - 1) : K) * (Nat.factorial (j - 1) : K) *
            (Nat.factorial (k - 1) : K)) •
          ((MvPolynomial.X 1 ^ j) ⊗ₜ[K]
            (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1)))
        + (((j + k - 3).choose (j - 2) : K) * (Nat.factorial (j - 1) : K) *
            (Nat.factorial (k - 1) : K)) •
          ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ (j - 1)) ⊗ₜ[K]
            (MvPolynomial.X 1 ^ k)) := by
    have h := tensorF_pow_shape (K := K) j k 1 hj hk (by omega) (by omega)
    simpa [show k - 2 + 1 = k - 1 by omega, show j - 1 - 1 = j - 2 by omega,
      show (2 : ℕ) - 1 = 1 by omega] using h
  by_cases hj3 : 3 ≤ j
  · have hC : ((tensorF (K := K)) ^ (j + k - 3))
        ((MvPolynomial.X 0 ^ (j - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ k))
        = (((j + k - 3).choose (j - 2) : K) * (Nat.factorial (j - 2) : K) *
              (Nat.factorial k : K)) •
            ((MvPolynomial.X 1 ^ j) ⊗ₜ[K]
              (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1)))
          + (((j + k - 3).choose (j - 3) : K) * (Nat.factorial (j - 2) : K) *
              (Nat.factorial k : K)) •
            ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ (j - 1)) ⊗ₜ[K]
              (MvPolynomial.X 1 ^ k)) := by
      have h := tensorF_pow_shape (K := K) j k 2 hj hk (by omega) (by omega)
      simpa [show k - 2 + 2 = k by omega, show j - 1 - 2 = j - 3 by omega,
        show (2 : ℕ) - 2 = 0 by omega] using h
    rw [nextHigh₂, map_add, map_sub, map_smul, hA, hB, hC]
    rw [coefA0 (K := K) j k hj hk, coefB0 (K := K) j k hj hk,
      coefA1 (K := K) j k hj hk, coefB1 (K := K) j k hj hk,
      coefA2 (K := K) j k hj hk, coefB2 (K := K) j k hj3 hk]
    set N : K := (Nat.factorial (j + k - 3) : K) with hN
    set W1 : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      (MvPolynomial.X 1 ^ j) ⊗ₜ[K] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1))
      with hW1
    set W2 : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (j - 1)) ⊗ₜ[K] (MvPolynomial.X 1 ^ k)
      with hW2
    have hc1 : N * ((k - 2 : ℕ) : K) - (2 : K) * (N * ((k - 1 : ℕ) : K))
        + N * ((k : ℕ) : K) = 0 := by
      have hk1 : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk2 : ((k - 2 : ℕ) : K) = (k : K) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
      rw [hk1, hk2]
      ring
    have hc2 : N * ((j : ℕ) : K) - (2 : K) * (N * ((j - 1 : ℕ) : K))
        + N * ((j - 2 : ℕ) : K) = 0 := by
      have hj1 : ((j - 1 : ℕ) : K) = (j : K) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have hj2 : ((j - 2 : ℕ) : K) = (j : K) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ j), Nat.cast_ofNat]
      rw [hj1, hj2]
      ring
    have hE : (N * ((k - 2 : ℕ) : K)) • W1 + (N * ((j : ℕ) : K)) • W2
        - (2 : K) • ((N * ((k - 1 : ℕ) : K)) • W1 + (N * ((j - 1 : ℕ) : K)) • W2)
        + ((N * ((k : ℕ) : K)) • W1 + (N * ((j - 2 : ℕ) : K)) • W2)
        = (N * ((k - 2 : ℕ) : K) - (2 : K) * (N * ((k - 1 : ℕ) : K))
              + N * ((k : ℕ) : K)) • W1
          + (N * ((j : ℕ) : K) - (2 : K) * (N * ((j - 1 : ℕ) : K))
              + N * ((j - 2 : ℕ) : K)) • W2 := by
      module
    rw [hE, hc1, hc2, zero_smul, zero_smul, add_zero]
  · have hj2 : j = 2 := by omega
    subst hj2
    have hC : ((tensorF (K := K)) ^ (2 + k - 3))
        ((MvPolynomial.X 0 ^ (2 - 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ⊗ₜ[K]
          (MvPolynomial.X 0 ^ k))
        = (Nat.factorial k : K) •
            ((MvPolynomial.X 1 ^ 2) ⊗ₜ[K]
              (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1))) := by
      have h := tensorF_pow_X1_sq_tmul_apply (K := K) k hk
      simpa [show 2 + k - 3 = k - 1 by omega] using h
    rw [nextHigh₂, map_add, map_sub, map_smul, hA, hB, hC]
    rw [coefA0 (K := K) 2 k (by omega) hk, coefB0 (K := K) 2 k (by omega) hk,
      coefA1 (K := K) 2 k (by omega) hk, coefB1 (K := K) 2 k (by omega) hk]
    set N : K := (Nat.factorial (2 + k - 3) : K) with hN
    set W1 : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      (MvPolynomial.X 1 ^ 2) ⊗ₜ[K] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (k - 1))
      with hW1
    set W2 : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (2 - 1)) ⊗ₜ[K] (MvPolynomial.X 1 ^ k)
      with hW2
    have hNk : (Nat.factorial k : K) = N * ((k : ℕ) : K) := by
      rw [hN]
      have hk1 : 2 + k - 3 = k - 1 := by omega
      have hfact : Nat.factorial k = k * Nat.factorial (k - 1) := by
        have h := Nat.factorial_succ (k - 1)
        simpa [show (k - 1) + 1 = k by omega] using h
      rw [hk1, hfact, Nat.cast_mul]
      ring
    rw [hNk]
    have hc1 : N * ((k - 2 : ℕ) : K) - (2 : K) * (N * ((k - 1 : ℕ) : K))
        + N * ((k : ℕ) : K) = 0 := by
      have hk1 : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk2 : ((k - 2 : ℕ) : K) = (k : K) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
      rw [hk1, hk2]
      ring
    have hc2 : N * ((2 : ℕ) : K) - (2 : K) * (N * ((1 : ℕ) : K)) = 0 := by
      ring
    have hE : (N * ((k - 2 : ℕ) : K)) • W1 + (N * ((2 : ℕ) : K)) • W2
        - (2 : K) • ((N * ((k - 1 : ℕ) : K)) • W1 + (N * ((1 : ℕ) : K)) • W2)
        + (N * ((k : ℕ) : K)) • W1
        = (N * ((k - 2 : ℕ) : K) - (2 : K) * (N * ((k - 1 : ℕ) : K))
              + N * ((k : ℕ) : K)) • W1
          + (N * ((2 : ℕ) : K) - (2 : K) * (N * ((1 : ℕ) : K))) • W2 := by
      module
    rw [hE, hc1, hc2, zero_smul, zero_smul, add_zero]

/-! ### The third Clebsch–Gordan map -/

set_option linter.unusedVariables false in
/-- The third Clebsch–Gordan map `V_{j+k-4} → V_j ⊗ V_k`: on the weight-string basis it
sends `f^i (X 0 ^ (j + k - 4))` to `f^i (nextHigh₂ K j k)` (diagonal `f = tensorF`). -/
noncomputable def cgMap₃ (K : Type*) [Field K] [CharZero K] (j k : ℕ) (hj : 2 ≤ j)
    (hk : 2 ≤ k) :
    spinSpace K (j + k - 4) →ₗ[K]
      TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (spinWeightBasis (K := K) (j + k - 4)).constr K
    (fun i : Fin (j + k - 4 + 1) => (tensorF (K := K) ^ (i : ℕ)) (nextHigh₂ K j k))

section ThirdCG

variable {K : Type*} [Field K] [CharZero K]

theorem cgMap₃_spinWeight (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (i : Fin (j + k - 4 + 1)) :
    cgMap₃ K j k hj hk ⟨spinWeight K (j + k - 4) i, spinWeight_mem (j + k - 4) i⟩
      = (tensorF (K := K) ^ (i : ℕ)) (nextHigh₂ K j k) := by
  rw [cgMap₃]
  have hb : (⟨spinWeight K (j + k - 4) i, spinWeight_mem (j + k - 4) i⟩ :
        spinSpace K (j + k - 4))
      = spinWeightBasis (K := K) (j + k - 4) i := by
    rw [spinWeightBasis_apply]
  rw [hb]
  exact (spinWeightBasis (K := K) (j + k - 4)).constr_basis K _ i

theorem cgMap₃_high (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    cgMap₃ K j k hj hk ⟨spinWeight K (j + k - 4) 0, spinWeight_mem (j + k - 4) 0⟩
      = nextHigh₂ K j k := by
  have h := cgMap₃_spinWeight (K := K) (j := j) (k := k) hj hk (0 : Fin (j + k - 4 + 1))
  simpa using h

theorem cgMap₃_spinF (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) (p : spinSpace K (j + k - 4)) :
    cgMap₃ K j k hj hk ⟨spinF (p : MvPolynomial (Fin 2) K), spinF_mem (j + k - 4) p.2⟩
      = tensorF (K := K) (cgMap₃ K j k hj hk p) := by
  have hcomp : (cgMap₃ K j k hj hk).comp (spinFSub (K := K) (j + k - 4))
      = (tensorF (K := K)).comp (cgMap₃ K j k hj hk) := by
    apply (spinWeightBasis (K := K) (j + k - 4)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases Nat.lt_or_ge (i : ℕ) (j + k - 4) with hlt | hge
    · let i' : Fin (j + k - 4 + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hbi : spinFSub (K := K) (j + k - 4) (spinWeightBasis (K := K) (j + k - 4) i)
          = spinWeightBasis (K := K) (j + k - 4) i' := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinF_spinWeight]
      have h1 : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) i')
          = (tensorF (K := K) ^ ((i : ℕ) + 1)) (nextHigh₂ K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 4) i' : spinSpace K (j + k - 4))
            = ⟨spinWeight K (j + k - 4) i', spinWeight_mem (j + k - 4) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k - 4) i']
        rw [cgMap₃_spinWeight]
      have h2 : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) i)
          = (tensorF (K := K) ^ (i : ℕ)) (nextHigh₂ K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 4) i : spinSpace K (j + k - 4))
            = ⟨spinWeight K (j + k - 4) i, spinWeight_mem (j + k - 4) i⟩ from
          spinWeightBasis_apply (K := K) (j + k - 4) i]
        rw [cgMap₃_spinWeight]
      rw [hbi, h1, h2, pow_succ', Module.End.mul_apply]
    · have hi : (i : ℕ) = j + k - 4 := by
        have := i.isLt
        omega
      have hbi : spinFSub (K := K) (j + k - 4)
          (spinWeightBasis (K := K) (j + k - 4) i) = 0 := by
        apply Subtype.ext
        rw [spinFSub_apply_coe, spinWeightBasis_apply, spinF_spinWeight, hi]
        exact spinWeight_eq_zero_of_lt (K := K) (by omega)
      have hcg : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) i)
          = (tensorF (K := K) ^ (j + k - 4)) (nextHigh₂ K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 4) i : spinSpace K (j + k - 4))
            = ⟨spinWeight K (j + k - 4) i, spinWeight_mem (j + k - 4) i⟩ from
          spinWeightBasis_apply (K := K) (j + k - 4) i]
        rw [cgMap₃_spinWeight, hi]
      rw [hbi, map_zero, hcg]
      rw [← Module.End.mul_apply, ← pow_succ']
      have hz : ((tensorF (K := K)) ^ (j + k - 4 + 1)) (nextHigh₂ K j k) = 0 := by
        have h := tensorF_pow_nextHigh₂_eq_zero (K := K) j k hj hk
        rwa [show j + k - 3 = j + k - 4 + 1 by omega] at h
      exact hz.symm
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinFSub_eq (j + k - 4) p]
  exact h

theorem cgMap₃_spinH (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) (p : spinSpace K (j + k - 4)) :
    cgMap₃ K j k hj hk ⟨spinH (p : MvPolynomial (Fin 2) K), spinH_mem (j + k - 4) p.2⟩
      = tensorH (K := K) (cgMap₃ K j k hj hk p) := by
  have hcoe : ((j + k - 4 : ℕ) : K) = (j : K) + (k : K) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ j + k), Nat.cast_add, Nat.cast_ofNat]
  have hcomp : (cgMap₃ K j k hj hk).comp (spinHSub (K := K) (j + k - 4))
      = (tensorH (K := K)).comp (cgMap₃ K j k hj hk) := by
    apply (spinWeightBasis (K := K) (j + k - 4)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have hbi : spinHSub (K := K) (j + k - 4) (spinWeightBasis (K := K) (j + k - 4) i)
        = (((j + k - 4 : ℕ) : K) - 2 * (i : K)) •
            spinWeightBasis (K := K) (j + k - 4) i := by
      apply Subtype.ext
      rw [spinHSub_apply_coe, spinWeightBasis_apply, spinH_spinWeight]
      simp
    have hcg : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) i)
        = (tensorF (K := K) ^ (i : ℕ)) (nextHigh₂ K j k) := by
      rw [show (spinWeightBasis (K := K) (j + k - 4) i : spinSpace K (j + k - 4))
          = ⟨spinWeight K (j + k - 4) i, spinWeight_mem (j + k - 4) i⟩ from
        spinWeightBasis_apply (K := K) (j + k - 4) i]
      rw [cgMap₃_spinWeight]
    rw [hbi, map_smul, hcg, tensorH_tensorF_pow_nextHigh₂ j k (i : ℕ) hj hk, hcoe]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinHSub_eq (j + k - 4) p]
  exact h

theorem cgMap₃_spinE (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) (p : spinSpace K (j + k - 4)) :
    cgMap₃ K j k hj hk ⟨spinE (p : MvPolynomial (Fin 2) K), spinE_mem (j + k - 4) p.2⟩
      = tensorE (K := K) (cgMap₃ K j k hj hk p) := by
  have hcoe : ((j + k - 4 : ℕ) : K) = (j : K) + (k : K) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ j + k), Nat.cast_add, Nat.cast_ofNat]
  have hcomp : (cgMap₃ K j k hj hk).comp (spinESub (K := K) (j + k - 4))
      = (tensorE (K := K)).comp (cgMap₃ K j k hj hk) := by
    apply (spinWeightBasis (K := K) (j + k - 4)).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases i with ⟨m, hm⟩
    rcases m with _ | n
    · have hbi : spinESub (K := K) (j + k - 4)
          (spinWeightBasis (K := K) (j + k - 4) ⟨0, hm⟩) = 0 := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply]
        simp [spinWeight, spinE_X0_pow]
      have hcg : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) ⟨0, hm⟩)
          = nextHigh₂ K j k := by
        rw [show (spinWeightBasis (K := K) (j + k - 4) ⟨0, hm⟩ :
              spinSpace K (j + k - 4))
            = ⟨spinWeight K (j + k - 4) (⟨0, hm⟩ : Fin (j + k - 4 + 1)),
                spinWeight_mem (j + k - 4) (⟨0, hm⟩ : Fin (j + k - 4 + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k - 4) ⟨0, hm⟩]
        rw [cgMap₃_spinWeight]
        simp
      rw [hbi, map_zero, hcg, tensorE_nextHigh₂ hj hk]
    · let i' : Fin (j + k - 4 + 1) := ⟨n, by omega⟩
      have hbi : spinESub (K := K) (j + k - 4)
          (spinWeightBasis (K := K) (j + k - 4) ⟨n + 1, hm⟩)
          = (((n : K) + 1) * (((j + k - 4 : ℕ) : K) - (n : K))) •
              spinWeightBasis (K := K) (j + k - 4) i' := by
        apply Subtype.ext
        rw [spinESub_apply_coe, spinWeightBasis_apply, spinWeightBasis_apply,
          spinE_spinWeight_succ]
        simp [i']
      have hcg' : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) i')
          = (tensorF (K := K) ^ n) (nextHigh₂ K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 4) i' : spinSpace K (j + k - 4))
            = ⟨spinWeight K (j + k - 4) i', spinWeight_mem (j + k - 4) i'⟩ from
          spinWeightBasis_apply (K := K) (j + k - 4) i']
        rw [cgMap₃_spinWeight]
      have hcg : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) ⟨n + 1, hm⟩)
          = (tensorF (K := K) ^ (n + 1)) (nextHigh₂ K j k) := by
        rw [show (spinWeightBasis (K := K) (j + k - 4) ⟨n + 1, hm⟩ :
              spinSpace K (j + k - 4))
            = ⟨spinWeight K (j + k - 4) (⟨n + 1, hm⟩ : Fin (j + k - 4 + 1)),
                spinWeight_mem (j + k - 4) (⟨n + 1, hm⟩ : Fin (j + k - 4 + 1))⟩ from
          spinWeightBasis_apply (K := K) (j + k - 4) ⟨n + 1, hm⟩]
        rw [cgMap₃_spinWeight]
      rw [hbi, map_smul, hcg', hcg, tensorE_tensorF_pow_nextHigh₂_succ j k n hj hk, hcoe]
  have h := congrArg (fun f => f p) hcomp
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← spinESub_eq (j + k - 4) p]
  exact h

end ThirdCG

/-- the string `f^i nextHigh₂`, `i < j + k - 3`, is linearly independent. -/
theorem linearIndependent_tensorF_nextHigh₂ [CharZero K] (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    LinearIndependent K (fun i : Fin (j + k - 4 + 1) =>
      ((tensorF (K := K)) ^ (i : ℕ)) (nextHigh₂ K j k)) := by
  let μ : Fin (j + k - 4 + 1) → K :=
    fun i => ((j : K) + (k : K) - 4) - 2 * ((i : ℕ) : K)
  have hμ : Function.Injective μ := by
    intro i i' h
    simp only [μ] at h
    have h2 : (2 : K) * ((i : ℕ) : K) = 2 * ((i' : ℕ) : K) := by
      calc (2 : K) * ((i : ℕ) : K)
          = ((j : K) + (k : K) - 4) - (((j : K) + (k : K) - 4) - 2 * ((i : ℕ) : K)) := by
              ring
        _ = ((j : K) + (k : K) - 4) - (((j : K) + (k : K) - 4) - 2 * ((i' : ℕ) : K)) := by
              rw [h]
        _ = 2 * ((i' : ℕ) : K) := by ring
    have hii : ((i : ℕ) : K) = ((i' : ℕ) : K) :=
      mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h2
    exact Fin.ext (Nat.cast_injective hii)
  have h_eigen : ∀ i : Fin (j + k - 4 + 1),
      (tensorH (K := K)).HasEigenvector (μ i)
        (((tensorF (K := K)) ^ (i : ℕ)) (nextHigh₂ K j k)) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      exact tensorH_tensorF_pow_nextHigh₂ j k (i : ℕ) hj hk
    · exact tensorF_pow_nextHigh₂_ne_zero j k (i : ℕ) hj hk (by have := i.isLt; omega)
  exact Module.End.eigenvectors_linearIndependent' (tensorH (K := K)) μ hμ _ h_eigen

/-- the third summand is an irreducible `V_{j+k-4}` inside `V_j ⊗ V_k`. -/
theorem cgMap₃_injective [CharZero K] (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    Function.Injective (cgMap₃ K j k hj hk) :=
  (spinWeightBasis (K := K) (j + k - 4)).injective_constr_of_linearIndependent
    (linearIndependent_tensorF_nextHigh₂ j k hj hk)

/-- `mulTensor` vanishes on the third summand. -/
theorem mulTensor_cgMap₃ [CharZero K] (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (p : spinSpace K (j + k - 4)) : mulTensor (K := K) (cgMap₃ K j k hj hk p) = 0 := by
  have hp : p = ∑ i : Fin (j + k - 4 + 1),
      (spinWeightBasis (K := K) (j + k - 4)).repr p i •
        spinWeightBasis (K := K) (j + k - 4) i :=
    ((spinWeightBasis (K := K) (j + k - 4)).sum_repr p).symm
  rw [hp, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, map_smul]
  have hcg : cgMap₃ K j k hj hk (spinWeightBasis (K := K) (j + k - 4) i)
      = ((tensorF (K := K)) ^ (i : ℕ)) (nextHigh₂ K j k) := by
    rw [show (spinWeightBasis (K := K) (j + k - 4) i : spinSpace K (j + k - 4))
        = ⟨spinWeight K (j + k - 4) i, spinWeight_mem (j + k - 4) i⟩ from
      spinWeightBasis_apply (K := K) (j + k - 4) i]
    rw [cgMap₃_spinWeight]
  rw [hcg, mulTensor_tensorF_pow, mulTensor_nextHigh₂ hj hk, map_zero, smul_zero]

/-- the range of the first map and the third summand are disjoint. -/
theorem disjoint_range_cgMap_cgMap₃ [CharZero K] (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    LinearMap.range (cgMap K j k) ⊓ LinearMap.range (cgMap₃ K j k hj hk) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_inf] at hz
  obtain ⟨p, rfl⟩ := hz.1
  obtain ⟨q, hq⟩ := hz.2
  have hmul := congrArg (fun w => mulTensor (K := K) w) hq
  rw [mulTensor_cgMap₃, mulTensor_cgMap] at hmul
  have hp0 : p = 0 := Subtype.ext hmul.symm
  rw [hp0, map_zero]
  exact Submodule.zero_mem _

/-- the dimension count of the sum of the first and third summands. -/
theorem finrank_range_sup₃ [CharZero K] (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    Module.finrank K ↥(LinearMap.range (cgMap K j k) ⊔
        LinearMap.range (cgMap₃ K j k hj hk))
      = (j + k + 1) + (j + k - 3) := by
  have h1 : FiniteDimensional K (spinSpace K (j + k)) :=
    FiniteDimensional.of_finrank_eq_succ (spinSpace_finrank (j + k))
  have h2 : FiniteDimensional K (spinSpace K (j + k - 4)) :=
    FiniteDimensional.of_finrank_eq_succ (spinSpace_finrank (j + k - 4))
  have hr1 : FiniteDimensional K (LinearMap.range (cgMap K j k)) :=
    FiniteDimensional.of_surjective (LinearMap.rangeRestrict (cgMap K j k))
      (LinearMap.surjective_rangeRestrict _)
  have hr2 : FiniteDimensional K (LinearMap.range (cgMap₃ K j k hj hk)) :=
    FiniteDimensional.of_surjective (LinearMap.rangeRestrict (cgMap₃ K j k hj hk))
      (LinearMap.surjective_rangeRestrict _)
  have hfin1 : Module.finrank K (LinearMap.range (cgMap K j k)) = j + k + 1 := by
    rw [LinearMap.finrank_range_of_inj (cgMap_injective j k), spinSpace_finrank]
  have hfin2 : Module.finrank K (LinearMap.range (cgMap₃ K j k hj hk)) = j + k - 3 := by
    rw [LinearMap.finrank_range_of_inj (cgMap₃_injective j k hj hk), spinSpace_finrank]
    omega
  have hdisj := disjoint_range_cgMap_cgMap₃ (K := K) j k hj hk
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (cgMap K j k)) (LinearMap.range (cgMap₃ K j k hj hk))
  rw [hdisj, finrank_bot, add_zero, hfin1, hfin2] at h
  exact h

end YangMills
