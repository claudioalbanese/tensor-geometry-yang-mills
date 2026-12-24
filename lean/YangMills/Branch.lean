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

/-! ### The series eigenpair is the branch -/

/-- **The energy of the series is close to `e₀`.**  For `16 β |λ| ≤ δ` the tail
`E(λ) - e₀ = ∑' k, e_{k+1} λ^{k+1}` is bounded by the geometric majorant with
`r = 4β|λ|/δ ≤ 1/4`: `|E(λ) - e₀| ≤ β|λ| (1 - r)⁻¹ ≤ δ/12 ≤ δ/2`. -/
theorem pertE_near (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) :
    |(∑' k, pertE a B i0 e0 k * lam ^ k) - e0| ≤ δ / 2 := by
  have hne := ne_of_gap a i0 e0 δ hδ hgap
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have h4 : 4 * β * |lam| < δ := by nlinarith
  have hE : Summable (fun k => pertE a B i0 e0 k * lam ^ k) :=
    summable_pertE a B i0 e0 δ β hδ hgap hβ0 hβ lam h4
  have hEabs : Summable (fun k => |pertE a B i0 e0 k * lam ^ k|) :=
    summable_pertE_abs a B i0 e0 δ β hδ hgap hβ0 hβ lam h4
  have hsplit : (∑' k, pertE a B i0 e0 k * lam ^ k)
      = e0 + ∑' k, pertE a B i0 e0 (k + 1) * lam ^ (k + 1) := by
    have h := hE.tsum_eq_zero_add
    have h00 : pertE a B i0 e0 0 * lam ^ 0 = e0 := by
      simp [pertE_zero]
    rw [h, h00]
  rw [hsplit, add_sub_cancel_left]
  set r := 4 * β * |lam| / δ with hr
  have hr0 : 0 ≤ r := by
    rw [hr]
    positivity
  have hrle : r ≤ 1 / 4 := by
    rw [hr, div_le_iff₀ hδ]
    nlinarith
  have hr1 : r < 1 := by linarith
  have hsum_abs : Summable (fun k : ℕ => |pertE a B i0 e0 (k + 1) * lam ^ (k + 1)|) :=
    (summable_nat_add_iff (f := fun k => |pertE a B i0 e0 k * lam ^ k|) 1).mpr hEabs
  have hbound : ∀ k : ℕ,
      |pertE a B i0 e0 (k + 1) * lam ^ (k + 1)| ≤ β * |lam| * r ^ k := by
    intro k
    rw [abs_mul, abs_pow]
    have hb := pertE_bound_geom a B i0 e0 δ β hne hδ hgap hβ0 hβ (k + 1) (by omega)
    have hsub : (k + 1) - 1 = k := by omega
    rw [hsub] at hb
    calc |pertE a B i0 e0 (k + 1)| * |lam| ^ (k + 1)
        ≤ (β * (4 * β / δ) ^ k) * |lam| ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = β * |lam| * r ^ k := by
          have hr' : r = (4 * β / δ) * |lam| := by rw [hr]; ring
          rw [hr', mul_pow, pow_succ]
          ring
  have hmain := tsum_abs_le_geom (fun k => pertE a B i0 e0 (k + 1) * lam ^ (k + 1))
    (β * |lam|) r hr0 hr1 hsum_abs hbound
  have hinv : (1 - r)⁻¹ ≤ 4 / 3 := by
    have h1 : (3 / 4 : ℝ) ≤ 1 - r := by linarith
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4) h1
    simpa [one_div] using h2
  calc |∑' k, pertE a B i0 e0 (k + 1) * lam ^ (k + 1)|
      ≤ β * |lam| * (1 - r)⁻¹ := hmain
    _ ≤ β * |lam| * (4 / 3) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ δ / 2 := by nlinarith

/-- **The series eigenpair is the branch.**  For `16 β |λ| ≤ δ` the limits
`E(λ) = ∑' k, e k λ^k` and `V(λ) = ∑' k, v k λ^k` satisfy the eigenvalue
equation, `V_{i₀}(λ) ≠ 0`, and `|E(λ) - e₀| ≤ δ/2`; hence, by `eigen_unique`,
*every* normalised eigenpair of `A + λ B` with energy in `|e' - e₀| ≤ δ/2`
coincides with the normalised series eigenpair. -/
theorem eigen_unique_series (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (e' : ℝ) (v' : Fin n → ℝ) (hnorm' : v' i0 = 1)
    (heq' : ∀ i, a i * v' i + lam * ∑ x, B i x * v' x = e' * v' i)
    (he' : |e' - e0| ≤ δ / 2) :
    e' = (∑' k, pertE a B i0 e0 k * lam ^ k) ∧
      v' = fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k) := by
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have h4 : 4 * β * |lam| < δ := by nlinarith
  have hEeq : ∀ i, (∑' k, pertE a B i0 e0 k * lam ^ k)
      * (∑' k, pertV a B i0 e0 k i * lam ^ k)
      = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k) :=
    fun i => tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam h4 i
  have hvac := pertV_vacuum_ge a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam
  have hc : (∑' k, pertV a B i0 e0 k i0 * lam ^ k) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hvac
    linarith
  have hnear := pertE_near a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam
  have hWnorm : (fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
      / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) i0 = 1 := by
    simp only
    exact div_self hc
  have hWeq : ∀ i, a i * ((∑' k, pertV a B i0 e0 k i * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k))
      + lam * ∑ x, B i x * ((∑' k, pertV a B i0 e0 k x * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k))
      = (∑' k, pertE a B i0 e0 k * lam ^ k)
        * ((∑' k, pertV a B i0 e0 k i * lam ^ k)
          / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) := by
    intro i
    have h := hEeq i
    have hsumdiv : (∑ x, B i x * ((∑' k, pertV a B i0 e0 k x * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)))
        = (∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k))
          / (∑' k, pertV a B i0 e0 k i0 * lam ^ k) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hsumdiv]
    field_simp
    linarith
  have h8 : 8 * β * |lam| < δ := by nlinarith
  have huniq := eigen_unique a B i0 e0 δ β lam
    (∑' k, pertE a B i0 e0 k * lam ^ k) e' ha0 hδ hgap hβ0 hβ
    (fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
      / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) v'
    hWnorm hnorm' hWeq heq' hnear he' h8
  exact ⟨huniq.1.symm, huniq.2.symm⟩

/-! ### The branch is the lowest eigenvalue -/

/-- At a maximiser of `|v|` the energy is within `|λ|β` of the diagonal value. -/
theorem eigen_at_max (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (β lam e : ℝ) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (v : Fin n → ℝ) (hv : v ≠ 0)
    (heq : ∀ i, a i * v i + lam * ∑ x, B i x * v x = e * v i)
    (j : Fin n) (hj : ∀ i, |v i| ≤ |v j|) :
    |a j - e| ≤ |lam| * β := by
  have hpos : 0 < |v j| := by
    rcases lt_or_ge 0 |v j| with h | h
    · exact h
    · exfalso
      apply hv
      funext i
      have h1 : |v i| ≤ |v j| := hj i
      have h2 : |v j| = 0 := le_antisymm h (abs_nonneg _)
      rw [h2] at h1
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have h1 : (a j - e) * v j = - (lam * ∑ x, B j x * v x) := by
    have := heq j
    linarith
  have habs : |a j - e| * |v j| ≤ |lam| * β * |v j| := by
    rw [← abs_mul, h1, abs_neg, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
    calc |∑ x, B j x * v x| ≤ ∑ x, |B j x * v x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |B j x| * |v x| := Finset.sum_congr rfl (fun x _ => abs_mul _ _)
      _ ≤ ∑ x, |B j x| * |v j| :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hj x) (abs_nonneg _))
      _ = (∑ x, |B j x|) * |v j| := by rw [Finset.sum_mul]
      _ ≤ β * |v j| := mul_le_mul_of_nonneg_right (hβ j) (abs_nonneg _)
  exact le_of_mul_le_mul_right habs hpos

/-- Normalising an eigenvector at the vacuum keeps it an eigenvector. -/
theorem normalise_eigen (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (lam e : ℝ) (v : Fin n → ℝ) (hv0 : v i0 ≠ 0)
    (heq : ∀ i, a i * v i + lam * ∑ x, B i x * v x = e * v i) :
    (fun i => v i / v i0) i0 = 1 ∧
      ∀ i, a i * (v i / v i0) + lam * ∑ x, B i x * (v x / v i0) = e * (v i / v i0) := by
  constructor
  · simp only
    exact div_self hv0
  · intro i
    have h := heq i
    have hsumdiv : (∑ x, B i x * (v x / v i0)) = (∑ x, B i x * v x) / v i0 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hsumdiv]
    field_simp
    linarith

/-- **The energy of the series is within `|λ|β` of `e₀`.**  The normalised series
eigenvector has `|W i| ≤ 1` (`eigen_vec_le`), so `eigen_energy_le` gives
`|E(λ) - e₀| ≤ |λ| β`. -/
theorem pertE_close (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) :
    |(∑' k, pertE a B i0 e0 k * lam ^ k) - e0| ≤ |lam| * β := by
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have h4 : 4 * β * |lam| < δ := by nlinarith
  have hEeq : ∀ i, (∑' k, pertE a B i0 e0 k * lam ^ k)
      * (∑' k, pertV a B i0 e0 k i * lam ^ k)
      = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k) :=
    fun i => tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam h4 i
  have hvac := pertV_vacuum_ge a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam
  have hc : (∑' k, pertV a B i0 e0 k i0 * lam ^ k) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hvac
    linarith
  have hnear := pertE_near a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam
  have hWnorm : (fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
      / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) i0 = 1 := by
    simp only
    exact div_self hc
  have hWeq : ∀ i, a i * ((∑' k, pertV a B i0 e0 k i * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k))
      + lam * ∑ x, B i x * ((∑' k, pertV a B i0 e0 k x * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k))
      = (∑' k, pertE a B i0 e0 k * lam ^ k)
        * ((∑' k, pertV a B i0 e0 k i * lam ^ k)
          / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) := by
    intro i
    have h := hEeq i
    have hsumdiv : (∑ x, B i x * ((∑' k, pertV a B i0 e0 k x * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)))
        = (∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k))
          / (∑' k, pertV a B i0 e0 k i0 * lam ^ k) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hsumdiv]
    field_simp
    linarith
  have hW1 : ∀ i, |(fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
      / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) i| ≤ 1 :=
    eigen_vec_le a B i0 e0 δ β lam (∑' k, pertE a B i0 e0 k * lam ^ k) ha0 hδ hgap hβ
      (fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) hWnorm hWeq hnear (by nlinarith)
  have := eigen_energy_le a B i0 e0 β lam (∑' k, pertE a B i0 e0 k * lam ^ k) 1 ha0 hβ
    _ hWnorm hWeq hW1 le_rfl
  simpa using this

/-- **The branch is the lowest eigenvalue.**  If the vacuum level `e₀ = a i₀` is
the bottom of the diagonal (`e₀ + δ ≤ a i` for `i ≠ i₀`) and `B` is symmetric
with row `ℓ¹` norms at most `β`, then for `16 β |λ| ≤ δ` the series eigenvalue
`E(λ)` is at most the energy of every nonzero eigenvector of `A + λ B`. -/
theorem eigen_branch_is_least (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ)
    (e' : ℝ) (v' : Fin n → ℝ) (hv' : v' ≠ 0)
    (heq' : ∀ i, a i * v' i + lam * ∑ x, B i x * v' x = e' * v' i) :
    (∑' k, pertE a B i0 e0 k * lam ^ k) ≤ e' := by
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have hblam : |lam| * β ≤ δ / 16 := by nlinarith
  have hnear := pertE_near a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
  have hclose := pertE_close a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam hlam
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v' i|)
    ⟨i0, Finset.mem_univ i0⟩
  have hmax : ∀ i, |v' i| ≤ |v' j| := fun i => hj i (Finset.mem_univ i)
  have hjeq := eigen_at_max a B β lam e' hβ v' hv' heq' j hmax
  by_cases hcase : |e' - e0| ≤ δ / 2
  · -- inside the window: the uniqueness theorem applies
    have hv'0 : v' i0 ≠ 0 := by
      intro hz
      have hjpos : 0 < |v' j| := by
        rcases lt_or_ge 0 |v' j| with h | h
        · exact h
        · exfalso
          apply hv'
          funext i
          have h1 : |v' i| ≤ |v' j| := hmax i
          have h2 : |v' j| = 0 := le_antisymm h (abs_nonneg _)
          rw [h2] at h1
          exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      have hji : j ≠ i0 := by
        intro h
        rw [h, hz, abs_zero] at hjpos
        exact lt_irrefl 0 hjpos
      have haj : e0 + δ ≤ a j := hgap j hji
      have h1 : e' ≤ e0 + δ / 2 := by linarith [(abs_le.mp hcase).2]
      have h2 : a j - |lam| * β ≤ e' := by linarith [(abs_le.mp hjeq).2]
      linarith
    have hnorm := normalise_eigen a B i0 lam e' v' hv'0 heq'
    have hEeq : ∀ i, (∑' k, pertE a B i0 e0 k * lam ^ k)
        * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
          + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k) :=
      fun i => tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam (by nlinarith) i
    have hvac := pertV_vacuum_ge a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
    have hc : (∑' k, pertV a B i0 e0 k i0 * lam ^ k) ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hvac
      linarith
    have hWnorm : (fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) i0 = 1 := by
      simp only
      exact div_self hc
    have hWeq : ∀ i, a i * ((∑' k, pertV a B i0 e0 k i * lam ^ k)
          / (∑' k, pertV a B i0 e0 k i0 * lam ^ k))
        + lam * ∑ x, B i x * ((∑' k, pertV a B i0 e0 k x * lam ^ k)
          / (∑' k, pertV a B i0 e0 k i0 * lam ^ k))
        = (∑' k, pertE a B i0 e0 k * lam ^ k)
          * ((∑' k, pertV a B i0 e0 k i * lam ^ k)
            / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) := by
      intro i
      have h := hEeq i
      have hsumdiv : (∑ x, B i x * ((∑' k, pertV a B i0 e0 k x * lam ^ k)
          / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)))
          = (∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k))
            / (∑' k, pertV a B i0 e0 k i0 * lam ^ k) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [hsumdiv]
      field_simp
      linarith
    have h8 : 8 * β * |lam| < δ := by nlinarith
    have huniq := eigen_unique a B i0 e0 δ β lam
      (∑' k, pertE a B i0 e0 k * lam ^ k) e' ha0 hδ hgap' hβ0 hβ
      (fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k)
        / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) (fun i => v' i / v' i0)
      hWnorm hnorm.1 hWeq hnorm.2 hnear hcase h8
    exact le_of_eq huniq.1
  · -- outside the window
    have hlt : δ / 2 < |e' - e0| := lt_of_not_ge hcase
    rcases lt_abs.mp hlt with hpos | hneg
    · -- e' > e₀ + δ/2 ≥ E
      linarith [(abs_le.mp hclose).2]
    · exfalso
      have hjeq' := abs_le.mp hjeq
      by_cases hji : j = i0
      · rw [hji, ha0] at hjeq'
        linarith [hjeq'.2, hblam]
      · have haj : e0 + δ ≤ a j := hgap j hji
        linarith [hjeq'.2, hblam]

/-! ### The cut and the branch -/

/-- Compression to the cut can only lower the `ℓ¹` norms of the rows. -/
theorem compress_row_le (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ) (L : ℕ)
    (i : Fin n) :
    ∑ x, |(levProj lev L * B * levProj lev L) i x| ≤ ∑ x, |B i x| := by
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [cutEntry]
  split_ifs <;> simp

/-- Compression to the cut preserves symmetry. -/
theorem compress_symm (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ) (L : ℕ)
    (hsym : ∀ i j, B i j = B j i) (i j : Fin n) :
    (levProj lev L * B * levProj lev L) i j = (levProj lev L * B * levProj lev L) j i := by
  rw [cutEntry, cutEntry, hsym i j]
  ring

/-- **The branch of the cut is the least eigenvalue of the cut matrix.**  The
compression `P B P` inherits both the symmetry and the row bound, so
`eigen_branch_is_least` applies to the cut matrix `A + λ P B P`. -/
theorem cut_branch_is_least (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (lev : Fin n → ℕ) (L : ℕ) (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0)
    (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) (e' : ℝ) (v' : Fin n → ℝ) (hv' : v' ≠ 0)
    (heq' : ∀ i, a i * v' i
        + lam * ∑ x, (levProj lev L * B * levProj lev L) i x * v' x = e' * v' i) :
    (∑' k, pertE a (levProj lev L * B * levProj lev L) i0 e0 k * lam ^ k) ≤ e' :=
  eigen_branch_is_least a (levProj lev L * B * levProj lev L) i0 e0 δ β ha0 hδ hgap
    hβ0 (fun i => le_trans (compress_row_le B lev L i) (hβ i)) lam hlam e' v' hv' heq'

/-- **Uniformity of the coefficient bound in the cut level.**  For `k ≤ L` the
cut's `k`-th eigenvalue coefficient equals the model's and satisfies the same
bound `β (4β/δ)^{k-1}`, the same constant `β` serving for every `L`. -/
theorem cut_bound_uniform (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (lev : Fin n → ℕ) (L : ℕ) (i0 : Fin n) (δ β : ℝ) (h0 : lev i0 = 0)
    (hlev0 : ∀ i, lev i = 0 → i = i0) (hsep : ∀ i, 0 < lev i → a i ≠ a i0)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - a i0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (k : ℕ) (hk : k ≤ L) (hk1 : 1 ≤ k) :
    |pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k|
      ≤ β * (4 * β / δ) ^ (k - 1) := by
  rw [← pertE_cut a B lev L i0 h0 hlev0 hsep hB k hk]
  exact pertE_bound_geom a B i0 (a i0) δ β
    (ne_of_gap a i0 (a i0) δ hδ hgap) hδ hgap hβ0 hβ k hk1

/-- **An eigenpair in the window has a nonzero vacuum component.**  If
`|e' - e₀| ≤ δ/2`, `v' ≠ 0` is an eigenvector of `A + λ B` with eigenvalue `e'`,
and `16 β |λ| ≤ δ`, then `v' i₀ ≠ 0`: otherwise the maximiser of `|v'|` is
excited and `|a j - e'| ≤ |λ|β` contradicts the separation `δ`. -/
theorem eigen_vacuum_ne (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ)
    (e' : ℝ) (v' : Fin n → ℝ) (hv' : v' ≠ 0)
    (heq' : ∀ i, a i * v' i + lam * ∑ x, B i x * v' x = e' * v' i)
    (he' : |e' - e0| ≤ δ / 2) :
    v' i0 ≠ 0 := by
  intro hz
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v' i|)
    ⟨i0, Finset.mem_univ i0⟩
  have hmax : ∀ i, |v' i| ≤ |v' j| := fun i => hj i (Finset.mem_univ i)
  have hjpos : 0 < |v' j| := by
    rcases lt_or_ge 0 |v' j| with h | h
    · exact h
    · exfalso
      apply hv'
      funext i
      have h1 : |v' i| ≤ |v' j| := hmax i
      have h2 : |v' j| = 0 := le_antisymm h (abs_nonneg _)
      rw [h2] at h1
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have hji : j ≠ i0 := by
    intro h
    rw [h, hz, abs_zero] at hjpos
    exact lt_irrefl 0 hjpos
  have haj : e0 + δ ≤ a j := hgap j hji
  have hjeq := eigen_at_max a B β lam e' hβ v' hv' heq' j hmax
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have hblam : |lam| * β ≤ δ / 16 := by nlinarith
  have h1 : e' ≤ e0 + δ / 2 := by linarith [(abs_le.mp he').2]
  have h2 : a j - |lam| * β ≤ e' := by linarith [(abs_le.mp hjeq).2]
  linarith

/-- **The ground energy of the branch is simple.**  If `e₀ = a i₀` is the bottom
of the diagonal, `B` has row `ℓ¹` norms at most `β` and `16 β |λ| ≤ δ`, then the
eigenspace of `A + λ B` at the series eigenvalue `E(λ)` is one-dimensional: any
two nonzero eigenvectors `v`, `w` with eigenvalue `E(λ)` are proportional. -/
theorem eigen_branch_simple (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ)
    (v w : Fin n → ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hev : ∀ i, a i * v i + lam * ∑ x, B i x * v x
      = (∑' k, pertE a B i0 e0 k * lam ^ k) * v i)
    (hew : ∀ i, a i * w i + lam * ∑ x, B i x * w x
      = (∑' k, pertE a B i0 e0 k * lam ^ k) * w i) :
    ∃ c : ℝ, w = c • v := by
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have hnear := pertE_near a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
  have hv0 : v i0 ≠ 0 :=
    eigen_vacuum_ne a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam _ v hv hev hnear
  have hw0 : w i0 ≠ 0 :=
    eigen_vacuum_ne a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam _ w hw hew hnear
  have hnv := normalise_eigen a B i0 lam _ v hv0 hev
  have hnw := normalise_eigen a B i0 lam _ w hw0 hew
  have h1 := (eigen_unique_series a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam hlam _
    (fun i => v i / v i0) hnv.1 hnv.2 hnear).2
  have h2 := (eigen_unique_series a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam hlam _
    (fun i => w i / w i0) hnw.1 hnw.2 hnear).2
  refine ⟨w i0 / v i0, ?_⟩
  funext i
  have h1i := congrFun h1 i
  have h2i := congrFun h2 i
  have hveq : v i / v i0 = w i / w i0 := by rw [h1i, h2i]
  rw [div_eq_div_iff hv0 hw0] at hveq
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hv0]
  linarith

/-- **A quantitative spectral gap at the branch.**  If `e₀ = a i₀` is the
bottom of the diagonal and `16 β |λ| ≤ δ`, then every eigenvector `v'` of
`A + λ B` which is *not* proportional to the series eigenvector has energy at
least `E(λ) + 7δ/16`: an eigenpair with `|e' - e₀| ≤ δ/2` is the branch itself. -/
theorem eigen_branch_gap (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ)
    (e' : ℝ) (v' : Fin n → ℝ) (hv' : v' ≠ 0)
    (heq' : ∀ i, a i * v' i + lam * ∑ x, B i x * v' x = e' * v' i)
    (hnp : ∀ c : ℝ, v' ≠ c • (fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k)) :
    (∑' k, pertE a B i0 e0 k * lam ^ k) + 7 * δ / 16 ≤ e' := by
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have hblam : |lam| * β ≤ δ / 16 := by nlinarith
  have hclose := pertE_close a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam hlam
  have hleast :=
    eigen_branch_is_least a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam e' v' hv' heq'
  by_contra hcon
  have hlt : e' < (∑' k, pertE a B i0 e0 k * lam ^ k) + 7 * δ / 16 :=
    lt_of_not_ge hcon
  have hElow : e0 - δ / 16 ≤ (∑' k, pertE a B i0 e0 k * lam ^ k) := by
    linarith [(abs_le.mp hclose).1]
  have hEhi : (∑' k, pertE a B i0 e0 k * lam ^ k) ≤ e0 + δ / 16 := by
    linarith [(abs_le.mp hclose).2]
  have hwin : |e' - e0| ≤ δ / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hv'0 : v' i0 ≠ 0 :=
    eigen_vacuum_ne a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam e' v' hv' heq' hwin
  have hser := eigen_unique_series a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam hlam e'
    (fun i => v' i / v' i0) (normalise_eigen a B i0 lam e' v' hv'0 heq').1
    (normalise_eigen a B i0 lam e' v' hv'0 heq').2 hwin
  have hvac := pertV_vacuum_ge a B i0 e0 δ β hδ hgap' hβ0 hβ lam hlam
  have hc : (∑' k, pertV a B i0 e0 k i0 * lam ^ k) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hvac
    linarith
  refine hnp (v' i0 / (∑' k, pertV a B i0 e0 k i0 * lam ^ k)) ?_
  funext i
  have hi := congrFun hser.2 i
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc]
  rw [div_eq_div_iff hv'0 hc] at hi
  linarith [hi]

/-- The gap statement for the cut matrix `A + λ P_L B P_L`. -/
theorem cut_branch_gap (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (lev : Fin n → ℕ) (L : ℕ) (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0)
    (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ)
    (e' : ℝ) (v' : Fin n → ℝ) (hv' : v' ≠ 0)
    (heq' : ∀ i, a i * v' i
        + lam * ∑ x, (levProj lev L * B * levProj lev L) i x * v' x = e' * v' i)
    (hnp : ∀ c : ℝ, v' ≠ c • (fun i => ∑' k,
        pertV a (levProj lev L * B * levProj lev L) i0 e0 k i * lam ^ k)) :
    (∑' k, pertE a (levProj lev L * B * levProj lev L) i0 e0 k * lam ^ k)
      + 7 * δ / 16 ≤ e' :=
  eigen_branch_gap a (levProj lev L * B * levProj lev L) i0 e0 δ β ha0 hδ hgap
    hβ0 (fun i => le_trans (compress_row_le B lev L i) (hβ i)) lam hlam e' v' hv'
    heq' hnp

/-- The simplicity statement for the cut matrix `A + λ P_L B P_L`. -/
theorem cut_branch_simple (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (lev : Fin n → ℕ) (L : ℕ) (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0)
    (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ)
    (v w : Fin n → ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hev : ∀ i, a i * v i
        + lam * ∑ x, (levProj lev L * B * levProj lev L) i x * v x
      = (∑' k, pertE a (levProj lev L * B * levProj lev L) i0 e0 k * lam ^ k) * v i)
    (hew : ∀ i, a i * w i
        + lam * ∑ x, (levProj lev L * B * levProj lev L) i x * w x
      = (∑' k, pertE a (levProj lev L * B * levProj lev L) i0 e0 k * lam ^ k) * w i) :
    ∃ c : ℝ, w = c • v :=
  eigen_branch_simple a (levProj lev L * B * levProj lev L) i0 e0 δ β ha0 hδ hgap
    hβ0 (fun i => le_trans (compress_row_le B lev L i) (hβ i)) lam hlam v w hv hw hev hew

/-! ### The cut ground energies converge to the branch -/

/-- **The cut ground energy converges to the branch.**  For `16 β |λ| ≤ δ` the
cut's series eigenvalue `E_L(λ)` agrees with the branch through order `L` and
both obey the bound `β(4β/δ)^{k-1}`, so
`|E_L(λ) - E(λ)| ≤ 2β|λ| r^L / (1 - r)` with `r = 4β|λ|/δ ≤ 1/4`: the cut
ground energies converge to `E(λ)`. -/
theorem cut_ground_converges (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (lev : Fin n → ℕ) (i0 : Fin n) (δ β : ℝ) (h0 : lev i0 = 0)
    (hlev0 : ∀ i, lev i = 0 → i = i0) (hsep : ∀ i, 0 < lev i → a i ≠ a i0)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - a i0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ) (L : ℕ) :
    |(∑' k, pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k * lam ^ k)
        - (∑' k, pertE a B i0 (a i0) k * lam ^ k)|
      ≤ 2 * β * |lam| * (4 * β * |lam| / δ) ^ L / (1 - 4 * β * |lam| / δ) := by
  have hne := ne_of_gap a i0 (a i0) δ hδ hgap
  have h0' : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have h4 : 4 * β * |lam| < δ := by nlinarith
  have hβ' : ∀ i, ∑ x, |(levProj lev L * B * levProj lev L) i x| ≤ β :=
    fun i => le_trans (compress_row_le B lev L i) (hβ i)
  have hE := summable_pertE a B i0 (a i0) δ β hδ hgap hβ0 hβ lam h4
  have hEc := summable_pertE a (levProj lev L * B * levProj lev L) i0 (a i0) δ β
    hδ hgap hβ0 hβ' lam h4
  have hΔ : Summable (fun k => (pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k
      - pertE a B i0 (a i0) k) * lam ^ k) := by
    refine (hEc.sub hE).congr (fun k => ?_)
    ring
  have hdiff : (∑' k, pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k * lam ^ k)
      - (∑' k, pertE a B i0 (a i0) k * lam ^ k)
      = ∑' k, (pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k
          - pertE a B i0 (a i0) k) * lam ^ k := by
    rw [← Summable.tsum_sub hEc hE]
    exact tsum_congr (fun k => by ring)
  rw [hdiff]
  -- split off the first `N = L + 1` terms
  have hsplit := hΔ.sum_add_tsum_nat_add (L + 1)
  have hzero : (∑ k ∈ Finset.range (L + 1),
      (pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k
        - pertE a B i0 (a i0) k) * lam ^ k) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hkL : k ≤ L := by
      have := Finset.mem_range.mp hk
      omega
    rw [pertE_cut a B lev L i0 h0 hlev0 hsep hB k hkL, sub_self, zero_mul]
  rw [hzero, zero_add] at hsplit
  rw [← hsplit]
  -- the geometric majorant
  set r := 4 * β * |lam| / δ with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrle : r ≤ 1 / 4 := by rw [hr, div_le_iff₀ hδ]; nlinarith
  have hr1 : r < 1 := by linarith
  have hΔabs : Summable (fun k : ℕ =>
      |(pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k
        - pertE a B i0 (a i0) k) * lam ^ k|) := hΔ.abs
  have hgabs : Summable (fun k : ℕ =>
      |(pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))
        - pertE a B i0 (a i0) (k + (L + 1))) * lam ^ (k + (L + 1))|) :=
    (summable_nat_add_iff (f := fun k : ℕ =>
      |(pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k
        - pertE a B i0 (a i0) k) * lam ^ k|) (L + 1)).mpr hΔabs
  have hbound : ∀ k : ℕ,
      |(pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))
        - pertE a B i0 (a i0) (k + (L + 1))) * lam ^ (k + (L + 1))|
      ≤ 2 * β * |lam| * r ^ L * r ^ k := by
    intro k
    rw [abs_mul, abs_pow]
    have h1 : |pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))
          - pertE a B i0 (a i0) (k + (L + 1))|
        ≤ |pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))|
          + |pertE a B i0 (a i0) (k + (L + 1))| := abs_sub _ _
    have hb1 := pertE_bound_geom a (levProj lev L * B * levProj lev L) i0 (a i0) δ β
      hne hδ hgap hβ0 hβ' (k + (L + 1)) (by omega)
    have hb2 := pertE_bound_geom a B i0 (a i0) δ β hne hδ hgap hβ0 hβ
      (k + (L + 1)) (by omega)
    have hkN : (k + (L + 1)) - 1 = k + L := by omega
    rw [hkN] at hb1 hb2
    have hA : |pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))
          - pertE a B i0 (a i0) (k + (L + 1))| * |lam| ^ (k + (L + 1))
        ≤ 2 * β * (4 * β / δ) ^ (k + L) * |lam| ^ (k + (L + 1)) := by
      calc |pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))
            - pertE a B i0 (a i0) (k + (L + 1))| * |lam| ^ (k + (L + 1))
          ≤ (|pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))|
              + |pertE a B i0 (a i0) (k + (L + 1))|) * |lam| ^ (k + (L + 1)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (β * (4 * β / δ) ^ (k + L) + β * (4 * β / δ) ^ (k + L))
              * |lam| ^ (k + (L + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [hb1, hb2]
        _ = 2 * β * (4 * β / δ) ^ (k + L) * |lam| ^ (k + (L + 1)) := by ring
    refine le_trans hA ?_
    have hR : 2 * β * |lam| * r ^ L * r ^ k
        = 2 * β * (4 * β / δ) ^ (k + L) * |lam| ^ (k + (L + 1)) := by
      have hrr : r = (4 * β / δ) * |lam| := by rw [hr]; ring
      rw [hrr, mul_pow, mul_pow]
      have h1 : |lam| ^ (k + (L + 1)) = |lam| * (|lam| ^ L * |lam| ^ k) := by
        rw [show k + (L + 1) = 1 + (L + k) by omega, pow_add, pow_add, pow_one]
      have h2 : (4 * β / δ) ^ (k + L) = (4 * β / δ) ^ L * (4 * β / δ) ^ k := by
        rw [show k + L = L + k by omega, pow_add]
      rw [h1, h2]
      ring
    rw [hR]
  have hmain := tsum_abs_le_geom (fun k : ℕ =>
      (pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + (L + 1))
        - pertE a B i0 (a i0) (k + (L + 1))) * lam ^ (k + (L + 1)))
    (2 * β * |lam| * r ^ L) r hr0 hr1 hgabs hbound
  refine le_trans hmain ?_
  rw [← div_eq_mul_inv]

/-! ### Summary of the branch picture -/

/-- **Item (i) at the branch: one statement.**  Let `e₀ = a i₀` be the bottom of
the diagonal with separation `δ`, let `B` be level graded (`lev i₀ = 0`, `i₀` the
only level-`0` index, `B` raising the level by at most one) with row `ℓ¹` norms
at most `β`.  Then for `16 β |λ| ≤ δ`:

* the series solve `(A + λB) V = E V`;
* `E(λ)` is the least eigenvalue of `A + λ B`;
* the branch is simple: every eigenvector with eigenvalue `E(λ)` is a multiple
  of `V`;
* the cut energies `E_L(λ)` converge to `E(λ)` with an explicit geometric rate. -/
theorem branch_summary (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → e0 + δ ≤ a i) (hlev : lev i0 = 0)
    (hlev0 : ∀ i, lev i = 0 → i = i0) (hsep : ∀ i, 0 < lev i → a i ≠ a i0)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ) :
    (∀ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k)
      = (∑' k, pertE a B i0 e0 k * lam ^ k)
        * (∑' k, pertV a B i0 e0 k i * lam ^ k))
    ∧ (∀ (e' : ℝ) (v' : Fin n → ℝ), v' ≠ 0 →
        (∀ i, a i * v' i + lam * ∑ x, B i x * v' x = e' * v' i) →
        (∑' k, pertE a B i0 e0 k * lam ^ k) ≤ e')
    ∧ (∀ (v w : Fin n → ℝ), v ≠ 0 → w ≠ 0 →
        (∀ i, a i * v i + lam * ∑ x, B i x * v x
          = (∑' k, pertE a B i0 e0 k * lam ^ k) * v i) →
        (∀ i, a i * w i + lam * ∑ x, B i x * w x
          = (∑' k, pertE a B i0 e0 k * lam ^ k) * w i) →
        ∃ c : ℝ, w = c • v)
    ∧ (∀ L, |(∑' k, pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k * lam ^ k)
        - (∑' k, pertE a B i0 e0 k * lam ^ k)|
      ≤ 2 * β * |lam| * (4 * β * |lam| / δ) ^ L / (1 - 4 * β * |lam| / δ)) := by
  have hgap' : ∀ i, i ≠ i0 → δ ≤ |a i - e0| := by
    intro i hi
    have h := hgap i hi
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a i - e0)]
    linarith
  have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
  have h4 : 4 * β * |lam| < δ := by nlinarith
  refine ⟨fun i => (tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap' hβ0 hβ lam h4 i).symm, ?_,
    ?_, ?_⟩
  · intro e' v' hv' heq'
    exact eigen_branch_is_least a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam e' v' hv' heq'
  · intro v w hv hw hev hew
    exact eigen_branch_simple a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam v w hv hw hev hew
  · intro L
    have hgap'' : ∀ i, i ≠ i0 → δ ≤ |a i - a i0| := by
      intro i hi
      simpa [ha0] using hgap' i hi
    simpa only [ha0] using
      cut_ground_converges a B lev i0 δ β hlev hlev0 hsep hB hδ hgap'' hβ0 hβ lam hlam L

end YangMills
