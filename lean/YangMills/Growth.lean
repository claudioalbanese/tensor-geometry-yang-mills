import Mathlib
import YangMills.Perturb

/-!
# The growth of the perturbative coefficients

The formal series of `YangMills.Perturb` is built coefficient by coefficient.
This module estimates those coefficients, by the classical majorant (Catalan)
argument, and deduces the convergence radius of the two series.

## Main results

* `pertE_step` : the eigenvalue recurrence collapses to `e (k+1) = ∑ x, B i0 x * v k x`,
  because `v j i0 = 0` at every positive order.
* `catalan_split`, `catalan_Icc` : the Catalan recursion in the two forms the
  induction needs.
* `pert_bound` : **the Catalan majorant**.  If the unperturbed eigenvalues are
  separated from `e₀` by `δ > 0` and every row of `B` has `ℓ¹` norm at most `β`,
  then
  `|v k i| ≤ Cat k · (β/δ)^k` and `|e k| ≤ β · Cat (k-1) · (β/δ)^{k-1}`.
* `pertE_bound_geom`, `pertV_bound_geom` : the geometric corollary,
  `Cat k ≤ 4^k`, so the coefficients grow at most like `(4β/δ)^k`.
* `summable_pertE`, `summable_pertV` : consequently the series
  `∑ k, e k λ^k` and `∑ k, v k i λ^k` converge for `|λ| · 4β < δ`.
-/

namespace YangMills

open Finset

variable {n : ℕ}

/-! ### The Catalan recursion in the two forms needed -/

/-- The Catalan recursion split at its ends: the interior sum plus the `i = j`
term gives `Cat (j+1)`. -/
theorem catalan_split (j : ℕ) :
    (∑ i ∈ Finset.range j, (catalan i : ℝ) * (catalan (j - i) : ℝ))
      + (catalan j : ℝ) = (catalan (j + 1) : ℝ) := by
  have h : (catalan (j + 1) : ℝ)
      = ∑ i ∈ Finset.range (j + 1),
          (catalan i : ℝ) * (catalan (j - i) : ℝ) := by
    have h' : catalan (j + 1)
        = ∑ i ∈ Finset.range (j + 1), catalan i * catalan (j - i) := by
      rw [catalan_succ',
        Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => catalan a * catalan b) j]
    rw [h', Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)
  rw [h, Finset.sum_range_succ, Nat.sub_self, catalan_zero]
  simp

/-- Reindexing `Icc 1 j` by `m ↦ m - 1`. -/
theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (j : ℕ) :
    (∑ m ∈ Finset.Icc 1 j, f (m - 1)) = ∑ i ∈ Finset.range j, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih, Finset.sum_range_succ]
      simp

/-- The interior Catalan sum, in the index range the induction produces. -/
theorem catalan_Icc (j : ℕ) :
    (∑ m ∈ Finset.Icc 1 j,
        (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ))
      = (catalan (j + 1) : ℝ) - (catalan j : ℝ) := by
  have h : (∑ m ∈ Finset.Icc 1 j,
        (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ))
      = ∑ i ∈ Finset.range j, (catalan i : ℝ) * (catalan (j - i) : ℝ) := by
    rw [← sum_Icc_one_eq_sum_range
      (fun i => (catalan i : ℝ) * (catalan (j - i) : ℝ)) j]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    rw [show j - (m - 1) = j + 1 - m by omega]
  rw [h, ← catalan_split j]
  ring

/-- The Catalan numbers are at most `4^k`. -/
theorem catalan_le_four_pow (k : ℕ) : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by
  have h : catalan k ≤ 4 ^ k := by
    rw [catalan_eq_centralBinom_div]
    exact le_trans (Nat.div_le_self _ _) (Nat.centralBinom_le_four_pow k)
  exact_mod_cast h

/-! ### The eigenvalue recurrence collapses -/

/-- At every positive order `v k (i₀) = 0`, so the second sum in `pertE_succ`
drops and the eigenvalue coefficients are simply `e (k+1) = ∑ x, B i₀ x * v k x`. -/
theorem pertE_step (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 : ℝ) (k : ℕ) :
    pertE a B i0 e0 (k + 1) = ∑ x, B i0 x * pertV a B i0 e0 k x := by
  rw [pertE_succ]
  have hzero :
      (∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i0) = 0 := by
    refine Finset.sum_eq_zero (fun m hm => ?_)
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + 1 - m ≠ 0)
    rw [hj, pertV_succ_i0 a B i0 e0 j, mul_zero]
  rw [hzero, sub_zero]

/-! ### The Catalan majorant -/

/-- **The Catalan majorant.**  Let `A = diagonal a` have its excited levels
separated from `e₀` by `δ > 0`, and let every row of `B` have `ℓ¹` norm at most
`β ≥ 0`.  Then the coefficients of the formal eigenvalue branch obey
`|v k i| ≤ Cat k · (β/δ)^k` and `|e k| ≤ β · Cat (k-1) · (β/δ)^{k-1}`. -/
theorem pert_bound (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hne : ∀ i, i ≠ i0 → a i ≠ e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) :
    (∀ k i, |pertV a B i0 e0 k i| ≤ (catalan k : ℝ) * (β / δ) ^ k) ∧
      (∀ k, 1 ≤ k → |pertE a B i0 e0 k| ≤
        β * ((catalan (k - 1) : ℝ) * (β / δ) ^ (k - 1))) := by
  set γ := β / δ with hγdef
  have hγ0 : 0 ≤ γ := div_nonneg hβ0 hδ.le
  have key : ∀ k, (∀ i, |pertV a B i0 e0 k i| ≤ (catalan k : ℝ) * γ ^ k) ∧
      (1 ≤ k → |pertE a B i0 e0 k| ≤ β * ((catalan (k - 1) : ℝ) * γ ^ (k - 1))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        refine ⟨fun i => ?_, fun h => by omega⟩
        rw [pertV_zero]
        simp only [catalan_zero, Nat.cast_one, pow_zero, mul_one]
        by_cases h : i = i0 <;> simp [h]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        subst hj
        have hVprev : ∀ m, m ≤ j → ∀ i,
            |pertV a B i0 e0 m i| ≤ (catalan m : ℝ) * γ ^ m :=
          fun m hm i => (ih m (by omega)).1 i
        have hEprev : ∀ m, 1 ≤ m → m ≤ j →
            |pertE a B i0 e0 m| ≤ β * ((catalan (m - 1) : ℝ) * γ ^ (m - 1)) :=
          fun m hm1 hm2 => (ih m (by omega)).2 hm1
        -- the bound on `v (j+1)`
        have hv : ∀ i, |pertV a B i0 e0 (j + 1) i| ≤
            (catalan (j + 1) : ℝ) * γ ^ (j + 1) := by
          intro i
          by_cases hii : i = i0
          · subst hii
            rw [pertV_succ_i0, abs_zero]
            positivity
          · have hrec := pert_rec a B i0 e0 hne j i
            have hv0i : pertV a B i0 e0 0 i = 0 := by
              rw [pertV_zero]
              simp [hii]
            rw [hv0i, mul_zero, zero_add] at hrec
            -- absolute values
            have habs : |a i - e0| * |pertV a B i0 e0 (j + 1) i|
                = |(∑ m ∈ Icc 1 j,
                      pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i)
                    - ∑ x, B i x * pertV a B i0 e0 j x| := by
              rw [← abs_mul, hrec]
            have htri : |(∑ m ∈ Icc 1 j,
                    pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i)
                  - ∑ x, B i x * pertV a B i0 e0 j x|
                ≤ (∑ m ∈ Icc 1 j,
                      |pertE a B i0 e0 m| * |pertV a B i0 e0 (j + 1 - m) i|)
                  + ∑ x, |B i x| * |pertV a B i0 e0 j x| := by
              refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
              · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
                exact Finset.sum_congr rfl (fun m _ => abs_mul _ _)
              · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
                exact Finset.sum_congr rfl (fun x _ => abs_mul _ _)
            -- the convolution term
            have hinner : (∑ m ∈ Icc 1 j,
                  |pertE a B i0 e0 m| * |pertV a B i0 e0 (j + 1 - m) i|)
                ≤ β * γ ^ j * ((catalan (j + 1) : ℝ) - (catalan j : ℝ)) := by
              have hterm : ∀ m ∈ Icc 1 j,
                  |pertE a B i0 e0 m| * |pertV a B i0 e0 (j + 1 - m) i|
                    ≤ β * (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ)
                        * γ ^ j := by
                intro m hm
                obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
                have h1 : |pertE a B i0 e0 m| ≤
                    β * ((catalan (m - 1) : ℝ) * γ ^ (m - 1)) := hEprev m hm1 hm2
                have h2 : |pertV a B i0 e0 (j + 1 - m) i| ≤
                    (catalan (j + 1 - m) : ℝ) * γ ^ (j + 1 - m) :=
                  hVprev (j + 1 - m) (by omega) i
                have hCat1 : (0 : ℝ) ≤ (catalan (m - 1) : ℝ) := by positivity
                have hg1 : (0 : ℝ) ≤ γ ^ (m - 1) := by positivity
                calc |pertE a B i0 e0 m| * |pertV a B i0 e0 (j + 1 - m) i|
                    ≤ (β * ((catalan (m - 1) : ℝ) * γ ^ (m - 1)))
                        * ((catalan (j + 1 - m) : ℝ) * γ ^ (j + 1 - m)) :=
                      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                  _ = β * (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ)
                        * γ ^ j := by
                      have hpow : γ ^ (m - 1) * γ ^ (j + 1 - m) = γ ^ j := by
                        rw [← pow_add, show m - 1 + (j + 1 - m) = j by omega]
                      calc β * ((catalan (m - 1) : ℝ) * γ ^ (m - 1))
                            * ((catalan (j + 1 - m) : ℝ) * γ ^ (j + 1 - m))
                          = β * (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ)
                              * (γ ^ (m - 1) * γ ^ (j + 1 - m)) := by ring
                        _ = β * (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ)
                              * γ ^ j := by rw [hpow]
              calc (∑ m ∈ Icc 1 j,
                    |pertE a B i0 e0 m| * |pertV a B i0 e0 (j + 1 - m) i|)
                  ≤ ∑ m ∈ Icc 1 j,
                      β * (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ)
                        * γ ^ j := Finset.sum_le_sum hterm
                _ = β * γ ^ j * ∑ m ∈ Icc 1 j,
                      (catalan (m - 1) : ℝ) * (catalan (j + 1 - m) : ℝ) := by
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl (fun m _ => by ring)
                _ = β * γ ^ j * ((catalan (j + 1) : ℝ) - (catalan j : ℝ)) := by
                      rw [catalan_Icc]
            -- the `B`-term
            have houter : (∑ x, |B i x| * |pertV a B i0 e0 j x|)
                ≤ β * ((catalan j : ℝ) * γ ^ j) := by
              calc (∑ x, |B i x| * |pertV a B i0 e0 j x|)
                  ≤ ∑ x, |B i x| * ((catalan j : ℝ) * γ ^ j) :=
                    Finset.sum_le_sum
                      (fun x _ => mul_le_mul_of_nonneg_left (hVprev j le_rfl x) (abs_nonneg _))
                _ = (∑ x, |B i x|) * ((catalan j : ℝ) * γ ^ j) := by
                    rw [Finset.sum_mul]
                _ ≤ β * ((catalan j : ℝ) * γ ^ j) :=
                    mul_le_mul_of_nonneg_right (hβ i) (by positivity)
            -- combine
            have htot : |a i - e0| * |pertV a B i0 e0 (j + 1) i|
                ≤ β * γ ^ j * (catalan (j + 1) : ℝ) := by
              have h2 : |a i - e0| * |pertV a B i0 e0 (j + 1) i|
                  ≤ (β * γ ^ j * ((catalan (j + 1) : ℝ) - (catalan j : ℝ)))
                    + β * ((catalan j : ℝ) * γ ^ j) := by
                rw [habs]
                exact le_trans htri (add_le_add hinner houter)
              have h3 : (β * γ ^ j * ((catalan (j + 1) : ℝ) - (catalan j : ℝ)))
                    + β * ((catalan j : ℝ) * γ ^ j)
                  = β * γ ^ j * (catalan (j + 1) : ℝ) := by ring
              linarith
            have hδv : |pertV a B i0 e0 (j + 1) i| * δ
                ≤ β * γ ^ j * (catalan (j + 1) : ℝ) := by
              rw [mul_comm]
              exact le_trans (mul_le_mul_of_nonneg_right (hgap i hii) (abs_nonneg _)) htot
            have hdiv : |pertV a B i0 e0 (j + 1) i|
                ≤ (β * γ ^ j * (catalan (j + 1) : ℝ)) / δ :=
              (le_div_iff₀ hδ).mpr hδv
            have heq : (β * γ ^ j * (catalan (j + 1) : ℝ)) / δ
                = (catalan (j + 1) : ℝ) * γ ^ (j + 1) := by
              rw [pow_succ, hγdef]
              field_simp
            exact le_trans hdiv (le_of_eq heq)
        -- the bound on `e (j+1)`
        refine ⟨hv, fun _ => ?_⟩
        have hsub : (j + 1) - 1 = j := by omega
        rw [hsub, pertE_step]
        calc |∑ x, B i0 x * pertV a B i0 e0 j x|
            ≤ ∑ x, |B i0 x * pertV a B i0 e0 j x| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x, |B i0 x| * |pertV a B i0 e0 j x| := by
              exact Finset.sum_congr rfl (fun x _ => abs_mul _ _)
          _ ≤ ∑ x, |B i0 x| * ((catalan j : ℝ) * γ ^ j) :=
              Finset.sum_le_sum
                (fun x _ => mul_le_mul_of_nonneg_left (hVprev j le_rfl x) (abs_nonneg _))
          _ = (∑ x, |B i0 x|) * ((catalan j : ℝ) * γ ^ j) := by rw [Finset.sum_mul]
          _ ≤ β * ((catalan j : ℝ) * γ ^ j) :=
              mul_le_mul_of_nonneg_right (hβ i0) (by positivity)
  exact ⟨fun k => (key k).1, fun k => (key k).2⟩

/-! ### The geometric corollary and the convergence radius -/

/-- The geometric form of the bound: `Cat k ≤ 4^k`, so the coefficients grow at
most like `(4β/δ)^k`. -/
theorem pertE_bound_geom (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hne : ∀ i, i ≠ i0 → a i ≠ e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (k : ℕ) (hk : 1 ≤ k) :
    |pertE a B i0 e0 k| ≤ β * (4 * β / δ) ^ (k - 1) := by
  have h := (pert_bound a B i0 e0 δ β hne hδ hgap hβ0 hβ).2 k hk
  refine le_trans h ?_
  have hCat : (catalan (k - 1) : ℝ) ≤ (4 : ℝ) ^ (k - 1) := catalan_le_four_pow _
  have hpow : (0 : ℝ) ≤ (β / δ) ^ (k - 1) := by positivity
  have hstep : (catalan (k - 1) : ℝ) * (β / δ) ^ (k - 1) ≤ (4 * β / δ) ^ (k - 1) := by
    calc (catalan (k - 1) : ℝ) * (β / δ) ^ (k - 1)
        ≤ (4 : ℝ) ^ (k - 1) * (β / δ) ^ (k - 1) := by
          exact mul_le_mul_of_nonneg_right hCat hpow
      _ = ((4 : ℝ) * (β / δ)) ^ (k - 1) := by rw [← mul_pow]
      _ = (4 * β / δ) ^ (k - 1) := by
          congr 1
          field_simp
  calc β * ((catalan (k - 1) : ℝ) * (β / δ) ^ (k - 1))
      ≤ β * (4 * β / δ) ^ (k - 1) := mul_le_mul_of_nonneg_left hstep hβ0

/-- The same in geometric form for the eigenvector coefficients. -/
theorem pertV_bound_geom (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hne : ∀ i, i ≠ i0 → a i ≠ e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (k : ℕ) (i : Fin n) :
    |pertV a B i0 e0 k i| ≤ (4 * β / δ) ^ k := by
  have h := (pert_bound a B i0 e0 δ β hne hδ hgap hβ0 hβ).1 k i
  refine le_trans h ?_
  have hCat : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := catalan_le_four_pow _
  have hpow : (0 : ℝ) ≤ (β / δ) ^ k := by positivity
  calc (catalan k : ℝ) * (β / δ) ^ k
      ≤ (4 : ℝ) ^ k * (β / δ) ^ k := mul_le_mul_of_nonneg_right hCat hpow
    _ = ((4 : ℝ) * (β / δ)) ^ k := by rw [← mul_pow]
    _ = (4 * β / δ) ^ k := by
        congr 1
        field_simp

/-- From the separation of the levels and the row bound, the diagonal is
nondegenerate. -/
theorem ne_of_gap (a : Fin n → ℝ) (i0 : Fin n) (e0 δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) : ∀ i, i ≠ i0 → a i ≠ e0 := by
  intro i hi h
  have h1 := hgap i hi
  rw [h, sub_self, abs_zero] at h1
  linarith

/-- **Convergence of the eigenvalue series.**  If the levels are separated by
`δ` and `B` has row `ℓ¹` norm at most `β`, then `∑ k, e k λ^k` is absolutely
convergent for `4 β |λ| < δ`. -/
theorem summable_pertE (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) :
    Summable (fun k => pertE a B i0 e0 k * lam ^ k) := by
  have hne := ne_of_gap a i0 e0 δ hδ hgap
  rw [← summable_nat_add_iff 1]
  have hr : 4 * β * |lam| / δ < 1 := by
    rw [div_lt_one hδ]
    exact hlam
  have hgeom : Summable (fun k : ℕ => β * |lam| * (4 * β * |lam| / δ) ^ k) := by
    have h0 : Summable (fun k : ℕ => (4 * β * |lam| / δ) ^ k) :=
      summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    exact h0.mul_left (β * |lam|)
  refine Summable.of_abs (f := fun k : ℕ => pertE a B i0 e0 (k + 1) * lam ^ (k + 1)) ?_
  refine Summable.of_nonneg_of_le
    (f := fun k : ℕ => β * |lam| * (4 * β * |lam| / δ) ^ k)
    (g := fun k : ℕ => |pertE a B i0 e0 (k + 1) * lam ^ (k + 1)|)
    (fun k => abs_nonneg _) (fun k => ?_) hgeom
  rw [abs_mul, abs_pow]
  have h1 := pertE_bound_geom a B i0 e0 δ β hne hδ hgap hβ0 hβ (k + 1) (by omega)
  have h2 : (k + 1) - 1 = k := by omega
  rw [h2] at h1
  calc |pertE a B i0 e0 (k + 1)| * |lam| ^ (k + 1)
      ≤ (β * (4 * β / δ) ^ k) * |lam| ^ (k + 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = β * |lam| * (4 * β * |lam| / δ) ^ k := by
        have hr' : 4 * β * |lam| / δ = (4 * β / δ) * |lam| := by ring
        rw [hr', mul_pow, pow_succ]
        ring

/-- **Convergence of the eigenvector series**, componentwise, in the same disc. -/
theorem summable_pertV (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) (i : Fin n) :
    Summable (fun k => pertV a B i0 e0 k i * lam ^ k) := by
  have hne := ne_of_gap a i0 e0 δ hδ hgap
  have hr : 4 * β * |lam| / δ < 1 := by
    rw [div_lt_one hδ]
    exact hlam
  have hgeom : Summable (fun k : ℕ => (4 * β * |lam| / δ) ^ k) :=
    summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  refine Summable.of_abs (f := fun k : ℕ => pertV a B i0 e0 k i * lam ^ k) ?_
  refine Summable.of_nonneg_of_le
    (f := fun k : ℕ => (4 * β * |lam| / δ) ^ k)
    (g := fun k : ℕ => |pertV a B i0 e0 k i * lam ^ k|)
    (fun k => abs_nonneg _) (fun k => ?_) hgeom
  rw [abs_mul, abs_pow]
  have h1 := pertV_bound_geom a B i0 e0 δ β hne hδ hgap hβ0 hβ k i
  calc |pertV a B i0 e0 k i| * |lam| ^ k
      ≤ (4 * β / δ) ^ k * |lam| ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (4 * β * |lam| / δ) ^ k := by
        have hr' : 4 * β * |lam| / δ = (4 * β / δ) * |lam| := by ring
        rw [hr', mul_pow]

end YangMills
