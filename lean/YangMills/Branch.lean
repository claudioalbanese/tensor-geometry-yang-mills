import Mathlib
import YangMills.Perturb
import YangMills.Growth

/-!
# The eigenpair branch: bounds and uniqueness

The series of `YangMills.Perturb` / `YangMills.Growth` produces an eigenpair
`(E(λ), V(λ))` of `A + λ B`.  This module shows that this eigenpair is *rigid*:
any normalised eigenpair whose energy lies in the window `|e - e₀| ≤ δ/2` obeys
the same estimates and must coincide with it.

## Main results

* `eigen_energy_le` : for a normalised eigenpair (`v i₀ = 1`) with `|v i| ≤ t`,
  `|e - e₀| ≤ |λ| β t`.
* `eigen_vec_le` : if moreover `|e - e₀| ≤ δ/2` and `4|λ|β < δ`, then
  `|v i| ≤ 1` for all `i`: the eigenvector is normalised in the sup norm.
* `eigen_unique` : two normalised eigenpairs with energies in the window
  `|e - e₀| ≤ δ/2` agree, provided `8β|λ| < δ`.
-/

namespace YangMills

open Finset

variable {n : ℕ}

/-- **The energy of a normalised eigenpair.**  If `v i₀ = 1`, `(A + λB) v = e v`
and `|v i| ≤ t`, then `|e - e₀| ≤ |λ| β t`: the equation at `i₀` reads
`e - e₀ = λ (B v)_{i₀}`. -/
theorem eigen_energy_le (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 β lam e t : ℝ) (ha0 : a i0 = e0)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (v : Fin n → ℝ) (hnorm : v i0 = 1)
    (heq : ∀ i, a i * v i + lam * ∑ x, B i x * v x = e * v i)
    (hv : ∀ i, |v i| ≤ t) (ht1 : 1 ≤ t) :
    |e - e0| ≤ |lam| * β * t := by
  have h0 := heq i0
  rw [hnorm, ha0, mul_one] at h0
  have hde : e - e0 = lam * ∑ x, B i0 x * v x := by linarith
  rw [hde, abs_mul]
  have hsum : |∑ x, B i0 x * v x| ≤ β * t := by
    calc |∑ x, B i0 x * v x| ≤ ∑ x, |B i0 x * v x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |B i0 x| * |v x| := Finset.sum_congr rfl (fun x _ => abs_mul _ _)
      _ ≤ ∑ x, |B i0 x| * t :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _))
      _ = (∑ x, |B i0 x|) * t := by rw [Finset.sum_mul]
      _ ≤ β * t := mul_le_mul_of_nonneg_right (hβ i0) (by linarith)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg lam)

/-- **The eigenvector is normalised in the sup norm.**  If `v i₀ = 1` solves
`(A + λB) v = e v` with `|e - e₀| ≤ δ/2` and `4|λ|β < δ`, then `|v i| ≤ 1` for
all `i`: the maximiser of `|v|` cannot sit on an excited level, because there the
separation `|a i - e| ≥ δ/2` contradicts `|λ|β < δ/2`. -/
theorem eigen_vec_le (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β lam e : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (v : Fin n → ℝ) (hnorm : v i0 = 1)
    (heq : ∀ i, a i * v i + lam * ∑ x, B i x * v x = e * v i)
    (he : |e - e0| ≤ δ / 2) (hlam : 4 * |lam| * β < δ) :
    ∀ i, |v i| ≤ 1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
    ⟨i0, Finset.mem_univ i0⟩
  have hmax : ∀ i, |v i| ≤ |v j| := fun i => hj i (Finset.mem_univ i)
  by_cases hji : j = i0
  · subst hji
    rw [hnorm, abs_one] at hmax
    exact hmax
  · exfalso
    have hsep : δ / 2 ≤ |a j - e| := by
      have h2 : |a j - e0| ≤ |a j - e| + |e - e0| := by
        calc |a j - e0| = |(a j - e) + (e - e0)| := by ring_nf
          _ ≤ |a j - e| + |e - e0| := abs_add_le _ _
      linarith [hgap j hji]
    have hbreq : (a j - e) * v j = - (lam * ∑ x, B j x * v x) := by
      have := heq j
      linarith
    have hble : |(a j - e) * v j| ≤ |lam| * β * |v j| := by
      rw [hbreq, abs_neg, abs_mul]
      have hsum : |∑ x, B j x * v x| ≤ β * |v j| := by
        calc |∑ x, B j x * v x| ≤ ∑ x, |B j x * v x| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x, |B j x| * |v x| := Finset.sum_congr rfl (fun x _ => abs_mul _ _)
          _ ≤ ∑ x, |B j x| * |v j| :=
              Finset.sum_le_sum
                (fun x _ => mul_le_mul_of_nonneg_left (hmax x) (abs_nonneg _))
          _ = (∑ x, |B j x|) * |v j| := by rw [Finset.sum_mul]
          _ ≤ β * |v j| := mul_le_mul_of_nonneg_right (hβ j) (abs_nonneg _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (abs_nonneg lam)
    have habs : (δ / 2) * |v j| ≤ |lam| * β * |v j| := by
      calc (δ / 2) * |v j| ≤ |a j - e| * |v j| :=
            mul_le_mul_of_nonneg_right hsep (abs_nonneg _)
        _ = |(a j - e) * v j| := by rw [abs_mul]
        _ ≤ |lam| * β * |v j| := hble
    have h1 : (1 : ℝ) ≤ |v j| := by
      have := hmax i0
      rwa [hnorm, abs_one] at this
    have hpos : 0 < |v j| := by linarith
    have hcon : δ / 2 ≤ |lam| * β := by
      by_contra hlt
      have hlt' : |lam| * β < δ / 2 := lt_of_not_ge hlt
      have := mul_lt_mul_of_pos_right hlt' hpos
      linarith [habs]
    nlinarith [abs_nonneg lam]

/-- **Uniqueness of the eigenpair in the window.**  Two normalised eigenpairs
(`v i₀ = v' i₀ = 1`) whose energies lie in `|e - e₀| ≤ δ/2` agree, provided
`8β|λ| < δ`: the difference `w = v - v'` satisfies `w i₀ = 0`,
`|e - e'| ≤ |λ|β ‖w‖`, and on the excited levels `|w i| ≤ (4|λ|β/δ) ‖w‖`, so
`‖w‖ = 0`. -/
theorem eigen_unique (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β lam e e' : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (v v' : Fin n → ℝ)
    (hnorm : v i0 = 1) (hnorm' : v' i0 = 1)
    (heq : ∀ i, a i * v i + lam * ∑ x, B i x * v x = e * v i)
    (heq' : ∀ i, a i * v' i + lam * ∑ x, B i x * v' x = e' * v' i)
    (he : |e - e0| ≤ δ / 2) (he' : |e' - e0| ≤ δ / 2)
    (hlam : 8 * β * |lam| < δ) :
    e = e' ∧ v = v' := by
  have h4 : 4 * |lam| * β < δ := by nlinarith [abs_nonneg lam]
  have hv : ∀ i, |v i| ≤ 1 :=
    eigen_vec_le a B i0 e0 δ β lam e ha0 hδ hgap hβ v hnorm heq he h4
  have hv' : ∀ i, |v' i| ≤ 1 :=
    eigen_vec_le a B i0 e0 δ β lam e' ha0 hδ hgap hβ v' hnorm' heq' he' h4
  set w : Fin n → ℝ := fun i => v i - v' i with hw
  set d : ℝ := e - e' with hd
  have hw0 : w i0 = 0 := by
    simp [hw, hnorm, hnorm']
  have hdiff : ∀ i, (a i - e) * w i + lam * ∑ x, B i x * w x = d * v' i := by
    intro i
    have h1 := heq i
    have h2 := heq' i
    have hsum : (∑ x, B i x * w x) = (∑ x, B i x * v x) - ∑ x, B i x * v' x := by
      simp only [hw]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hsum]
    simp only [hw, hd]
    linarith
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|)
    ⟨i0, Finset.mem_univ i0⟩
  have hmax : ∀ i, |w i| ≤ |w j| := fun i => hj i (Finset.mem_univ i)
  have hsum_le : ∀ i : Fin n, |∑ x, B i x * w x| ≤ β * |w j| := by
    intro i
    calc |∑ x, B i x * w x| ≤ ∑ x, |B i x * w x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |B i x| * |w x| := Finset.sum_congr rfl (fun x _ => abs_mul _ _)
      _ ≤ ∑ x, |B i x| * |w j| :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hmax x) (abs_nonneg _))
      _ = (∑ x, |B i x|) * |w j| := by rw [Finset.sum_mul]
      _ ≤ β * |w j| := mul_le_mul_of_nonneg_right (hβ i) (abs_nonneg _)
  have hd_le : |d| ≤ |lam| * β * |w j| := by
    have h0 := hdiff i0
    rw [hw0, mul_zero, zero_add, hnorm'] at h0
    have hde : d = lam * ∑ x, B i0 x * w x := by
      rw [mul_one] at h0
      exact h0.symm
    rw [hde, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum_le i0) (abs_nonneg lam)
  have hw_le : ∀ i, |w i| ≤ (4 * |lam| * β / δ) * |w j| := by
    intro i
    by_cases hii : i = i0
    · subst hii
      rw [hw0, abs_zero]
      positivity
    · have hsep : δ / 2 ≤ |a i - e| := by
        have h2 : |a i - e0| ≤ |a i - e| + |e - e0| := by
          calc |a i - e0| = |(a i - e) + (e - e0)| := by ring_nf
            _ ≤ |a i - e| + |e - e0| := abs_add_le _ _
        linarith [hgap i hii]
      have h1 : |(a i - e) * w i| ≤ 2 * (|lam| * β * |w j|) := by
        have hsplit : (a i - e) * w i
            = d * v' i - lam * ∑ x, B i x * w x := by linarith [hdiff i]
        rw [hsplit]
        have hb1 : |d * v' i| ≤ |lam| * β * |w j| := by
          rw [abs_mul]
          calc |d| * |v' i| ≤ |d| * 1 :=
                mul_le_mul_of_nonneg_left (hv' i) (abs_nonneg _)
            _ = |d| := mul_one _
            _ ≤ |lam| * β * |w j| := hd_le
        have hb2 : |lam * ∑ x, B i x * w x| ≤ |lam| * β * |w j| := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hsum_le i) (abs_nonneg lam)
        calc |d * v' i - lam * ∑ x, B i x * w x|
            ≤ |d * v' i| + |lam * ∑ x, B i x * w x| := abs_sub _ _
          _ ≤ |lam| * β * |w j| + |lam| * β * |w j| := add_le_add hb1 hb2
          _ = 2 * (|lam| * β * |w j|) := by ring
      have h3 : δ / 2 * |w i| ≤ 2 * (|lam| * β * |w j|) := by
        calc δ / 2 * |w i| ≤ |a i - e| * |w i| :=
              mul_le_mul_of_nonneg_right hsep (abs_nonneg _)
          _ = |(a i - e) * w i| := by rw [abs_mul]
          _ ≤ 2 * (|lam| * β * |w j|) := h1
      have hpos : 0 < δ / 2 := by linarith
      have hdiv : |w i| ≤ (2 * (|lam| * β * |w j|)) / (δ / 2) := by
        rw [le_div_iff₀ hpos]
        linarith [h3]
      calc |w i| ≤ (2 * (|lam| * β * |w j|)) / (δ / 2) := hdiv
        _ = (4 * |lam| * β / δ) * |w j| := by
            field_simp
            ring
  have hM : |w j| = 0 := by
    have h := hw_le j
    have hfac : 4 * |lam| * β / δ < 1 := by
      rw [div_lt_one hδ]
      nlinarith [abs_nonneg lam]
    nlinarith [h, abs_nonneg (w j)]
  have hwzero : ∀ i, w i = 0 := by
    intro i
    have h := hmax i
    rw [hM] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  constructor
  · have hdz : |d| ≤ 0 := by
      have := hd_le
      rw [hM, mul_zero] at this
      exact this
    have hd0 : d = 0 := abs_eq_zero.mp (le_antisymm hdz (abs_nonneg _))
    simp only [hd] at hd0
    linarith
  · funext i
    have h := hwzero i
    simp only [hw] at h
    linarith

end YangMills
