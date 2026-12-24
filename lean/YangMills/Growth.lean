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

/-- **Absolute convergence of the eigenvalue series.**  If the levels are
separated by `δ` and `B` has row `ℓ¹` norm at most `β`, then `∑ k, |e k λ^k|`
converges for `4 β |λ| < δ`. -/
theorem summable_pertE_abs (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) :
    Summable (fun k => |pertE a B i0 e0 k * lam ^ k|) := by
  have hne := ne_of_gap a i0 e0 δ hδ hgap
  rw [← summable_nat_add_iff 1]
  have hr : 4 * β * |lam| / δ < 1 := by
    rw [div_lt_one hδ]
    exact hlam
  have hgeom : Summable (fun k : ℕ => β * |lam| * (4 * β * |lam| / δ) ^ k) := by
    have h0 : Summable (fun k : ℕ => (4 * β * |lam| / δ) ^ k) :=
      summable_geometric_of_norm_lt_one
        (by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    exact h0.mul_left (β * |lam|)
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

/-- **Convergence of the eigenvalue series.**  If the levels are separated by
`δ` and `B` has row `ℓ¹` norm at most `β`, then `∑ k, e k λ^k` is absolutely
convergent for `4 β |λ| < δ`. -/
theorem summable_pertE (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) :
    Summable (fun k => pertE a B i0 e0 k * lam ^ k) :=
  (summable_pertE_abs a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam).of_abs

/-- **Absolute convergence of the eigenvector series**, componentwise. -/
theorem summable_pertV_abs (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) (i : Fin n) :
    Summable (fun k => |pertV a B i0 e0 k i * lam ^ k|) := by
  have hne := ne_of_gap a i0 e0 δ hδ hgap
  have hr : 4 * β * |lam| / δ < 1 := by
    rw [div_lt_one hδ]
    exact hlam
  have hgeom : Summable (fun k : ℕ => (4 * β * |lam| / δ) ^ k) :=
    summable_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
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

/-- **Convergence of the eigenvector series**, componentwise, in the same disc. -/
theorem summable_pertV (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) (i : Fin n) :
    Summable (fun k => pertV a B i0 e0 k i * lam ^ k) :=
  (summable_pertV_abs a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam i).of_abs

/-! ### The limit of the series solves the eigenvalue equation -/

/-- A shifted sum: `∑' k, f (k+1) = ∑' k, f k - f 0`. -/
theorem tsum_succ_eq (f : ℕ → ℝ) (hf : Summable f) :
    (∑' k, f (k + 1)) = (∑' k, f k) - f 0 := by
  have h := hf.tsum_eq_zero_add
  linarith

/-- The Cauchy-product reindexing: the `n`-th coefficient of the product of the
two series is the sum over the antidiagonal `k + l = n`, written with
`Finset.range`. -/
theorem sum_range_mul_lam (f g : ℕ → ℝ) (lam : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (f k * lam ^ k) * (g (n - k) * lam ^ (n - k)))
      = (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) * lam ^ n := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc (f k * lam ^ k) * (g (n - k) * lam ^ (n - k))
      = f k * g (n - k) * (lam ^ k * lam ^ (n - k)) := by ring
    _ = f k * g (n - k) * lam ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]

/-- **The limit of the formal solution is an eigenpair.**  For `4 β |λ| < δ` the
series `∑ k, e k λ^k` and `∑ k, v k i λ^k` converge absolutely, and their
limits `E(λ)`, `V(λ)` satisfy
`E(λ) V_i(λ) = a_i V_i(λ) + λ ∑_x B_{ix} V_x(λ)` for every `i`: summing the
coefficient identity `pert_order` against `λ^k` gives exactly the eigenvalue
equation `(A + λB) v = e v`. -/
theorem tsum_eigen_equation (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) (i : Fin n) :
    (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑' k, pertV a B i0 e0 k i * lam ^ k)
      = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k) := by
  have hne := ne_of_gap a i0 e0 δ hδ hgap
  -- absolute convergence
  have hEabs := summable_pertE_abs a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam
  have hVabs : ∀ j, Summable (fun k => |pertV a B i0 e0 k j * lam ^ k|) :=
    fun j => summable_pertV_abs a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam j
  have hE : Summable (fun k => pertE a B i0 e0 k * lam ^ k) := hEabs.of_abs
  have hV : ∀ j, Summable (fun k => pertV a B i0 e0 k j * lam ^ k) :=
    fun j => (hVabs j).of_abs
  have hEabs' : Summable (fun k => ‖pertE a B i0 e0 k * lam ^ k‖) := by
    simpa only [Real.norm_eq_abs] using hEabs
  have hVabs' : ∀ j, Summable (fun k => ‖pertV a B i0 e0 k j * lam ^ k‖) := by
    intro j
    simpa only [Real.norm_eq_abs] using hVabs j
  -- the shifted eigenvector sum
  have hshiftV : (∑' k : ℕ, pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
      = (∑' k, pertV a B i0 e0 k i * lam ^ k) - pertV a B i0 e0 0 i := by
    have h := tsum_succ_eq (fun k => pertV a B i0 e0 k i * lam ^ k) (hV i)
    simpa using h
  -- the coefficient identity, multiplied by `λ^{k+1}`
  have hterm : ∀ k : ℕ,
      a i * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
          + (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1)
        = e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
          + (∑ m ∈ Finset.Icc 1 (k + 1),
                pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1) := by
    intro k
    have ho := pert_order a B i0 e0 hne (k + 1) (by omega) i
    have hk1 : k + 1 - 1 = k := by omega
    rw [hk1, pertE_zero] at ho
    calc a i * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
          + (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1)
        = (a i * pertV a B i0 e0 (k + 1) i
            + ∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1) := by ring
      _ = (e0 * pertV a B i0 e0 (k + 1) i
            + ∑ m ∈ Finset.Icc 1 (k + 1),
                pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1) := by
            rw [ho]
      _ = e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
            + (∑ m ∈ Finset.Icc 1 (k + 1),
                pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1) := by
            ring
  -- the summability of the four pieces
  have sA : Summable (fun k : ℕ => a i * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))) :=
    ((summable_nat_add_iff (f := fun k => pertV a B i0 e0 k i * lam ^ k) 1).mpr
      (hV i)).mul_left (a i)
  have sC : Summable (fun k : ℕ => e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))) :=
    ((summable_nat_add_iff (f := fun k => pertV a B i0 e0 k i * lam ^ k) 1).mpr
      (hV i)).mul_left e0
  have sB : Summable (fun k : ℕ => (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1)) := by
    have hr : 4 * β * |lam| / δ < 1 := by
      rw [div_lt_one hδ]
      exact hlam
    have hgeom : Summable (fun k : ℕ => β * |lam| * (4 * β * |lam| / δ) ^ k) := by
      have h0 : Summable (fun k : ℕ => (4 * β * |lam| / δ) ^ k) :=
        summable_geometric_of_norm_lt_one
          (by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
      exact h0.mul_left (β * |lam|)
    refine Summable.of_abs (f := fun k : ℕ =>
      (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1)) ?_
    refine Summable.of_nonneg_of_le
      (f := fun k : ℕ => β * |lam| * (4 * β * |lam| / δ) ^ k)
      (g := fun k : ℕ => |(∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1)|)
      (fun k => abs_nonneg _) (fun k => ?_) hgeom
    rw [abs_mul, abs_pow]
    have hsum : |∑ x, B i x * pertV a B i0 e0 k x|
        ≤ β * (4 * β / δ) ^ k := by
      calc |∑ x, B i x * pertV a B i0 e0 k x|
          ≤ ∑ x, |B i x * pertV a B i0 e0 k x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x, |B i x| * |pertV a B i0 e0 k x| :=
            Finset.sum_congr rfl (fun x _ => abs_mul _ _)
        _ ≤ ∑ x, |B i x| * (4 * β / δ) ^ k :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
              (pertV_bound_geom a B i0 e0 δ β hne hδ hgap hβ0 hβ k x) (abs_nonneg _))
        _ = (∑ x, |B i x|) * (4 * β / δ) ^ k := by rw [Finset.sum_mul]
        _ ≤ β * (4 * β / δ) ^ k :=
            mul_le_mul_of_nonneg_right (hβ i) (by positivity)
    calc |∑ x, B i x * pertV a B i0 e0 k x| * |lam| ^ (k + 1)
        ≤ (β * (4 * β / δ) ^ k) * |lam| ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = β * |lam| * (4 * β * |lam| / δ) ^ k := by
          have hr' : 4 * β * |lam| / δ = (4 * β / δ) * |lam| := by ring
          rw [hr', mul_pow, pow_succ]
          ring
  -- the Cauchy product
  set cc : ℕ → ℝ := fun n => ∑ m ∈ Finset.range (n + 1),
    pertE a B i0 e0 m * pertV a B i0 e0 (n - m) i with hcc
  have hcauchy : (∑' k, pertE a B i0 e0 k * lam ^ k)
        * (∑' k, pertV a B i0 e0 k i * lam ^ k)
      = ∑' n, cc n * lam ^ n := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hEabs' (hVabs' i)]
    refine tsum_congr (fun n => ?_)
    exact sum_range_mul_lam (fun k => pertE a B i0 e0 k)
      (fun k => pertV a B i0 e0 k i) lam n
  have hccabs : Summable (fun n : ℕ => cc n * lam ^ n) := by
    have h := summable_norm_sum_mul_range_of_summable_norm
      (f := fun k => pertE a B i0 e0 k * lam ^ k)
      (g := fun k => pertV a B i0 e0 k i * lam ^ k) hEabs' (hVabs' i)
    refine Summable.of_norm (f := fun n : ℕ => cc n * lam ^ n) ?_
    refine h.congr (fun n => ?_)
    rw [← sum_range_mul_lam (fun k => pertE a B i0 e0 k)
      (fun k => pertV a B i0 e0 k i) lam n]
  have hcc0 : cc 0 = e0 * pertV a B i0 e0 0 i := by
    simp [hcc, pertE_zero]
  -- the `Icc` form of the Cauchy coefficient
  have hrel : ∀ k : ℕ,
      (∑ m ∈ Finset.Icc 1 (k + 1),
          pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1)
        = cc (k + 1) * lam ^ (k + 1)
          - e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1)) := by
    intro k
    have hsplit : cc (k + 1)
        = (∑ m ∈ Finset.Icc 1 (k + 1),
            pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i)
          + e0 * pertV a B i0 e0 (k + 1) i := by
      have hset : Finset.range (k + 2) = insert 0 (Finset.Icc 1 (k + 1)) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hcc]
      simp only
      rw [show Finset.range (k + 1 + 1) = insert 0 (Finset.Icc 1 (k + 1)) from hset,
        Finset.sum_insert (by simp [Finset.mem_Icc]), pertE_zero, Nat.sub_zero]
      ring
    rw [hsplit]
    ring
  have s1 : Summable (fun k : ℕ => cc (k + 1) * lam ^ (k + 1)) :=
    (summable_nat_add_iff (f := fun n => cc n * lam ^ n) 1).mpr hccabs
  have sD : Summable (fun k : ℕ => (∑ m ∈ Finset.Icc 1 (k + 1),
      pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1)) := by
    rw [show (fun k : ℕ => (∑ m ∈ Finset.Icc 1 (k + 1),
        pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1))
      = fun k => cc (k + 1) * lam ^ (k + 1)
          - e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1)) from funext hrel]
    exact s1.sub sC
  -- the four pieces of the sum
  have hA : (∑' k : ℕ, a i * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1)))
      = a i * ((∑' k, pertV a B i0 e0 k i * lam ^ k) - pertV a B i0 e0 0 i) := by
    rw [tsum_mul_left, hshiftV]
  have hC : (∑' k : ℕ, e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1)))
      = e0 * ((∑' k, pertV a B i0 e0 k i * lam ^ k) - pertV a B i0 e0 0 i) := by
    rw [tsum_mul_left, hshiftV]
  have hB : (∑' k : ℕ, (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1))
      = lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k) := by
    have h1 : (fun k : ℕ => (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1))
        = fun k => lam * ∑ x : Fin n, B i x * (pertV a B i0 e0 k x * lam ^ k) := by
      funext k
      rw [pow_succ, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [h1, tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun x k => B i x * (pertV a B i0 e0 k x * lam ^ k))
      (fun x _ => (hV x).mul_left (B i x))]
    exact Finset.sum_congr rfl (fun x _ => by rw [tsum_mul_left])
  have hDsum : (∑' k : ℕ, (∑ m ∈ Finset.Icc 1 (k + 1),
        pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1))
      = (∑' k : ℕ, cc (k + 1) * lam ^ (k + 1))
        - e0 * (∑' k : ℕ, pertV a B i0 e0 (k + 1) i * lam ^ (k + 1)) := by
    rw [show (fun k : ℕ => (∑ m ∈ Finset.Icc 1 (k + 1),
        pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1))
      = fun k => cc (k + 1) * lam ^ (k + 1)
          - e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1)) from funext hrel,
      Summable.tsum_sub s1 sC, tsum_mul_left]
  have hD : (∑' k : ℕ, (∑ m ∈ Finset.Icc 1 (k + 1),
        pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1))
      = (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        - e0 * (∑' k, pertV a B i0 e0 k i * lam ^ k) := by
    rw [hDsum, tsum_succ_eq (fun n => cc n * lam ^ n) hccabs, hcc0, hshiftV, ← hcauchy]
    ring
  -- assemble
  have hsum : (∑' k : ℕ, (a i * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
        + (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1)))
      = (∑' k : ℕ, (e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
        + (∑ m ∈ Finset.Icc 1 (k + 1),
            pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1))) := by
    simp only [hterm]
  have hLHS : (∑' k : ℕ, (a i * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
          + (∑ x, B i x * pertV a B i0 e0 k x) * lam ^ (k + 1)))
      = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k)
        - a i * pertV a B i0 e0 0 i := by
    rw [Summable.tsum_add sA sB, hA, hB]
    ring
  have hRHS : (∑' k : ℕ, (e0 * (pertV a B i0 e0 (k + 1) i * lam ^ (k + 1))
          + (∑ m ∈ Finset.Icc 1 (k + 1),
              pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i) * lam ^ (k + 1)))
      = (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        - e0 * pertV a B i0 e0 0 i := by
    rw [Summable.tsum_add sC sD, hC, hD]
    ring
  rw [hLHS, hRHS] at hsum
  -- the `i = i₀` case
  have hv0 : pertV a B i0 e0 0 i = if i = i0 then (1 : ℝ) else 0 :=
    congrFun (pertV_zero a B i0 e0) i
  by_cases hii : i = i0
  · subst hii
    simp only [hv0, ↓reduceIte, ha0, mul_one] at hsum
    rw [ha0]
    linarith
  · simp only [hv0, hii, ↓reduceIte, mul_zero] at hsum
    linarith

/-! ### The Rayleigh quotient of the limiting eigenvector -/

/-- **The Rayleigh identity.**  Multiplying the eigenvalue equation
`E V_i = a_i V_i + λ ∑_x B_{ix} V_x` by `V_i` and summing over `i` gives
`E ∑_i V_i² = ∑_i a_i V_i² + λ ∑_i ∑_x B_{ix} V_i V_x`. -/
theorem tsum_eigen_rayleigh (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 4 * β * |lam| < δ) :
    (∑' k, pertE a B i0 e0 k * lam ^ k)
        * (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
      = ∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
        + lam * ∑ i, ∑ x, B i x * (∑' k, pertV a B i0 e0 k i * lam ^ k)
            * (∑' k, pertV a B i0 e0 k x * lam ^ k) := by
  have hrow : ∀ i : Fin n,
      (∑' k, pertE a B i0 e0 k * lam ^ k) * (∑' k, pertV a B i0 e0 k i * lam ^ k)
        = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
          + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k) :=
    fun i => tsum_eigen_equation a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam i
  have hterm : ∀ i : Fin n,
      (∑' k, pertE a B i0 e0 k * lam ^ k)
          * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
        = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
          + lam * (∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k))
              * (∑' k, pertV a B i0 e0 k i * lam ^ k) := by
    intro i
    calc (∑' k, pertE a B i0 e0 k * lam ^ k)
          * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
        = ((∑' k, pertE a B i0 e0 k * lam ^ k)
            * (∑' k, pertV a B i0 e0 k i * lam ^ k))
            * (∑' k, pertV a B i0 e0 k i * lam ^ k) := by ring
      _ = (a i * (∑' k, pertV a B i0 e0 k i * lam ^ k)
            + lam * ∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k))
            * (∑' k, pertV a B i0 e0 k i * lam ^ k) := by rw [hrow i]
      _ = a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
            + lam * (∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k))
                * (∑' k, pertV a B i0 e0 k i * lam ^ k) := by ring
  calc (∑' k, pertE a B i0 e0 k * lam ^ k)
        * (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
      = ∑ i, (∑' k, pertE a B i0 e0 k * lam ^ k)
          * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2 := by
        rw [Finset.mul_sum]
    _ = ∑ i, (a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
          + lam * (∑ x, B i x * (∑' k, pertV a B i0 e0 k x * lam ^ k))
              * (∑' k, pertV a B i0 e0 k i * lam ^ k)) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
        + lam * ∑ i, ∑ x, B i x * (∑' k, pertV a B i0 e0 k i * lam ^ k)
            * (∑' k, pertV a B i0 e0 k x * lam ^ k) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_assoc]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun x _ => by ring)

/-- The same, in quotient form: when the limiting eigenvector is nonzero, `E(λ)`
is its Rayleigh quotient. -/
theorem tsum_eigen_rayleigh_div (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 δ β : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ) (hlam : 4 * β * |lam| < δ)
    (hN : (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) ≠ 0) :
    (∑' k, pertE a B i0 e0 k * lam ^ k)
      = (∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
          + lam * ∑ i, ∑ x, B i x * (∑' k, pertV a B i0 e0 k i * lam ^ k)
              * (∑' k, pertV a B i0 e0 k x * lam ^ k))
        / (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) := by
  rw [eq_div_iff hN]
  exact tsum_eigen_rayleigh a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam

/-! ### The sign of the second-order shift -/

/-- **Level repulsion.**  If the vacuum row of `B` is symmetric
(`B i₀ x = B x i₀`) and the excited levels lie above `e₀`, then the
second-order coefficient is non-positive,
`e₂ = -∑_{x ≠ i₀} B_{i₀x}B_{x i₀}/(a_x - e₀) ≤ 0`, and it vanishes exactly
when the vacuum row of `B` off `i₀` vanishes. -/
theorem pertE_two_nonpos (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 : ℝ) (hsym : ∀ x, B i0 x = B x i0) (hgt : ∀ x, x ≠ i0 → e0 < a x) :
    pertE a B i0 e0 2 ≤ 0 ∧
      (pertE a B i0 e0 2 = 0 ↔ ∀ x, x ≠ i0 → B i0 x = 0) := by
  have hterm : ∀ x ∈ Finset.univ.erase i0,
      (0 : ℝ) ≤ B i0 x * B x i0 / (a x - e0) := by
    intro x hx
    have hxne : x ≠ i0 := (Finset.mem_erase.mp hx).1
    have hpos : 0 < a x - e0 := by linarith [hgt x hxne]
    have hsq : B i0 x * B x i0 = B i0 x * B i0 x := by rw [hsym x]
    rw [hsq]
    exact div_nonneg (mul_self_nonneg _) hpos.le
  have hsum : (0 : ℝ) ≤ ∑ x ∈ Finset.univ.erase i0, B i0 x * B x i0 / (a x - e0) :=
    Finset.sum_nonneg hterm
  constructor
  · rw [pertE_two]
    linarith
  · constructor
    · intro hzero x hxne
      have hS : (∑ x ∈ Finset.univ.erase i0, B i0 x * B x i0 / (a x - e0)) = 0 := by
        rw [pertE_two] at hzero
        linarith
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hS x
        (Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩)
      have hpos : a x - e0 ≠ 0 := by linarith [hgt x hxne]
      rw [div_eq_zero_iff] at hx0
      rcases hx0 with h | h
      · have h2 : B i0 x * B i0 x = 0 := by rwa [← hsym x] at h
        exact mul_self_eq_zero.mp h2
      · exact absurd h hpos
    · intro hB
      rw [pertE_two]
      have hS : (∑ x ∈ Finset.univ.erase i0, B i0 x * B x i0 / (a x - e0)) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hxne : x ≠ i0 := (Finset.mem_erase.mp hx).1
        rw [hB x hxne, zero_mul, zero_div]
      rw [hS, neg_zero]

/-! ### The location of the limiting eigenvalue -/

/-- **Quadratic-form bound.**  If `B` is symmetric with every row of `ℓ¹` norm
at most `β`, then `|Vᵀ B V| ≤ β ‖V‖²` for every vector `V`. -/
theorem quad_form_bound (B : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) (β : ℝ)
    (hsym : ∀ i x, B i x = B x i) (hrow : ∀ i, ∑ x, |B i x| ≤ β) :
    |∑ i, ∑ x, B i x * V i * V x| ≤ β * ∑ i, V i ^ 2 := by
  have habs : |∑ i, ∑ x, B i x * V i * V x|
      ≤ ∑ i, ∑ x, |B i x| * |V i| * |V x| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum (fun x _ => by rw [abs_mul, abs_mul])
  have hamgm : ∀ i x : Fin n,
      |B i x| * |V i| * |V x| ≤ |B i x| * ((V i) ^ 2 + (V x) ^ 2) / 2 := by
    intro i x
    have h1 : |V i| * |V x| ≤ ((V i) ^ 2 + (V x) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|V i| - |V x|), sq_abs (V i), sq_abs (V x)]
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (B i x))
    calc |B i x| * |V i| * |V x| = |B i x| * (|V i| * |V x|) := by ring
      _ ≤ |B i x| * (((V i) ^ 2 + (V x) ^ 2) / 2) := h2
      _ = |B i x| * ((V i) ^ 2 + (V x) ^ 2) / 2 := by ring
  have hstep : ∑ i, ∑ x, |B i x| * |V i| * |V x|
      ≤ ∑ i, ∑ x, |B i x| * ((V i) ^ 2 + (V x) ^ 2) / 2 :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun x _ => hamgm i x))
  have hA : ∑ i, ∑ x, |B i x| * (V i) ^ 2 = ∑ i, (V i) ^ 2 * ∑ x, |B i x| := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hB : ∑ i, ∑ x, |B i x| * (V x) ^ 2 = ∑ x, (V x) ^ 2 * ∑ i, |B i x| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcol : ∀ x : Fin n, ∑ i, |B i x| ≤ β := by
    intro x
    have h1 : ∑ i, |B i x| = ∑ i, |B x i| :=
      Finset.sum_congr rfl (fun i _ => by rw [hsym i x])
    rw [h1]
    exact hrow x
  have hfin : ∑ i, ∑ x, |B i x| * ((V i) ^ 2 + (V x) ^ 2) / 2
      = ((∑ i, (V i) ^ 2 * ∑ x, |B i x|) + ∑ x, (V x) ^ 2 * ∑ i, |B i x|) / 2 := by
    have hsplit : ∑ i, ∑ x, |B i x| * ((V i) ^ 2 + (V x) ^ 2) / 2
        = (1 / 2) * ∑ i, ∑ x, (|B i x| * (V i) ^ 2 + |B i x| * (V x) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hsplit]
    have hsum2 : ∑ i, ∑ x, (|B i x| * (V i) ^ 2 + |B i x| * (V x) ^ 2)
        = (∑ i, ∑ x, |B i x| * (V i) ^ 2) + ∑ i, ∑ x, |B i x| * (V x) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib)
    rw [hsum2, hA, hB]
    ring
  have h1 : ∑ i, (V i) ^ 2 * ∑ x, |B i x| ≤ β * ∑ i, (V i) ^ 2 := by
    calc ∑ i, (V i) ^ 2 * ∑ x, |B i x|
        ≤ ∑ i, (V i) ^ 2 * β :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _))
      _ = β * ∑ i, (V i) ^ 2 := by rw [← Finset.sum_mul]; ring
  have h2 : ∑ x, (V x) ^ 2 * ∑ i, |B i x| ≤ β * ∑ i, (V i) ^ 2 := by
    calc ∑ x, (V x) ^ 2 * ∑ i, |B i x|
        ≤ ∑ x, (V x) ^ 2 * β :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hcol x) (sq_nonneg _))
      _ = β * ∑ i, (V i) ^ 2 := by rw [← Finset.sum_mul]; ring
  calc |∑ i, ∑ x, B i x * V i * V x|
      ≤ ∑ i, ∑ x, |B i x| * |V i| * |V x| := habs
    _ ≤ ∑ i, ∑ x, |B i x| * ((V i) ^ 2 + (V x) ^ 2) / 2 := hstep
    _ = ((∑ i, (V i) ^ 2 * ∑ x, |B i x|) + ∑ x, (V x) ^ 2 * ∑ i, |B i x|) / 2 := hfin
    _ ≤ (β * ∑ i, (V i) ^ 2 + β * ∑ i, (V i) ^ 2) / 2 := by linarith
    _ = β * ∑ i, (V i) ^ 2 := by ring

/-- **Location of the limiting eigenvalue.**  If `B` is symmetric with row `ℓ¹`
norms at most `β` and every diagonal value `a i` lies in `[α, α']`, then for
`4 β |λ| < δ` the limiting eigenvalue lies in `[α - |λ| β, α' + |λ| β]`. -/
theorem tsum_eigen_mem (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β α α' : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i x, B i x = B x i)
    (hα : ∀ i, α ≤ a i) (hα' : ∀ i, a i ≤ α') (lam : ℝ) (hlam : 4 * β * |lam| < δ)
    (hN : (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) ≠ 0) :
    α - |lam| * β ≤ ∑' k, pertE a B i0 e0 k * lam ^ k ∧
      ∑' k, pertE a B i0 e0 k * lam ^ k ≤ α' + |lam| * β := by
  have hNN : 0 < ∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2 := by
    rcases lt_or_eq_of_le
        (Finset.sum_nonneg (fun i _ => sq_nonneg (∑' k, pertV a B i0 e0 k i * lam ^ k)))
      with h | h
    · exact h
    · exact absurd h.symm hN
  have hray := tsum_eigen_rayleigh_div a B i0 e0 δ β ha0 hδ hgap hβ0 hβ lam hlam hN
  have hQ := quad_form_bound B (fun i => ∑' k, pertV a B i0 e0 k i * lam ^ k) β hsym hβ
  have hA_lo : α * (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
      ≤ ∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_right (hα i) (sq_nonneg _))
  have hA_hi : ∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2
      ≤ α' * (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_right (hα' i) (sq_nonneg _))
  have hElo : α ≤ (∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
        / (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) := by
    rw [le_div_iff₀ hNN]
    exact hA_lo
  have hEhi : (∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
        / (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) ≤ α' := by
    rw [div_le_iff₀ hNN]
    exact hA_hi
  have hdiff : (∑' k, pertE a B i0 e0 k * lam ^ k)
        - (∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
            / (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
      = lam * (∑ i, ∑ x, B i x * (∑' k, pertV a B i0 e0 k i * lam ^ k)
            * (∑' k, pertV a B i0 e0 k x * lam ^ k))
          / (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) := by
    rw [hray]
    field_simp
    ring
  have habs : |(∑' k, pertE a B i0 e0 k * lam ^ k)
        - (∑ i, a i * (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
            / (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)| ≤ |lam| * β := by
    rw [hdiff, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2),
      div_le_iff₀ hNN]
    have h1 := mul_le_mul_of_nonneg_left hQ (abs_nonneg lam)
    nlinarith [h1]
  have hle := abs_le.mp habs
  constructor
  · linarith [hle.1, hElo]
  · linarith [hle.2, hEhi]

/-! ### The limiting eigenvector does not vanish -/

/-- **The vacuum component of the limiting eigenvector stays away from `0`.**
For `16 β |λ| ≤ δ` the tail of `V_{i₀}(λ) = 1 + ∑' k, v_{k+1}(i₀) λ^{k+1}` is
bounded by the geometric majorant with `r = 4(β/δ)|λ| ≤ 1/4`, hence by `1/3`;
so `1/2 ≤ |V_{i₀}(λ)|`. -/
theorem pertV_vacuum_ge (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) :
    (1 / 2 : ℝ) ≤ |∑' k, pertV a B i0 e0 k i0 * lam ^ k| := by
  have hne := ne_of_gap a i0 e0 δ hδ hgap
  have h4 : 4 * β * |lam| < δ := by
    have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
    nlinarith
  have hV : Summable (fun k => pertV a B i0 e0 k i0 * lam ^ k) :=
    summable_pertV a B i0 e0 δ β hδ hgap hβ0 hβ lam h4 i0
  have hVabs : Summable (fun k => |pertV a B i0 e0 k i0 * lam ^ k|) :=
    summable_pertV_abs a B i0 e0 δ β hδ hgap hβ0 hβ lam h4 i0
  have hsplit : (∑' k, pertV a B i0 e0 k i0 * lam ^ k)
      = 1 + ∑' k, pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1) := by
    have h := hV.tsum_eq_zero_add
    have h0 : pertV a B i0 e0 0 i0 * lam ^ 0 = 1 := by
      simp [pertV_zero]
    rw [h, h0]
  -- the geometric majorant
  set γ := β / δ with hγ
  set r := 4 * γ * |lam| with hr
  have hγ0 : 0 ≤ γ := div_nonneg hβ0 hδ.le
  have hr0 : 0 ≤ r := by positivity
  have hrle : r ≤ 1 / 4 := by
    have h1 : γ * |lam| ≤ 1 / 16 := by
      rw [hγ, div_mul_eq_mul_div, div_le_iff₀ hδ]
      nlinarith [hlam]
    rw [hr]
    nlinarith
  have hrlt1 : r < 1 := by linarith
  have hbase : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  have hgeom_sum : Summable (fun k : ℕ => r ^ (k + 1)) :=
    (summable_nat_add_iff (f := fun k => r ^ k) 1).mpr hbase
  have hgeom_val : (∑' k : ℕ, r ^ (k + 1)) = r * (1 - r)⁻¹ := by
    have h1 : (∑' k : ℕ, r ^ (k + 1)) = ∑' k : ℕ, r ^ k * r := by
      simp only [pow_succ]
    rw [h1, tsum_mul_right, tsum_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])]
    ring
  have hgeom_le : (∑' k : ℕ, r ^ (k + 1)) ≤ 1 / 3 := by
    rw [hgeom_val, ← div_eq_mul_inv, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - r)]
    nlinarith
  -- the termwise comparison
  have hcmp : ∀ k : ℕ,
      |pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1)| ≤ r ^ (k + 1) := by
    intro k
    rw [abs_mul, abs_pow]
    have hb := (pert_bound a B i0 e0 δ β hne hδ hgap hβ0 hβ).1 (k + 1) i0
    have hc : (catalan (k + 1) : ℝ) ≤ (4 : ℝ) ^ (k + 1) := catalan_le_four_pow _
    calc |pertV a B i0 e0 (k + 1) i0| * |lam| ^ (k + 1)
        ≤ ((catalan (k + 1) : ℝ) * (β / δ) ^ (k + 1)) * |lam| ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ ((4 : ℝ) ^ (k + 1) * (β / δ) ^ (k + 1)) * |lam| ^ (k + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = r ^ (k + 1) := by
          rw [← mul_pow, ← mul_pow, hr, hγ]
  have hSabs : Summable (fun k : ℕ => |pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1)|) :=
    (summable_nat_add_iff (f := fun k => |pertV a B i0 e0 k i0 * lam ^ k|) 1).mpr hVabs
  have hS_le : |∑' k : ℕ, pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1)| ≤ 1 / 3 := by
    have h1 : |∑' k : ℕ, pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1)|
        ≤ ∑' k : ℕ, |pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1)| := by
      have h := norm_tsum_le_tsum_norm
        (f := fun k : ℕ => pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1))
        (by simpa only [Real.norm_eq_abs] using hSabs)
      simpa only [Real.norm_eq_abs] using h
    refine le_trans h1 (le_trans ?_ hgeom_le)
    exact Summable.tsum_le_tsum hcmp hSabs hgeom_sum
  rw [hsplit]
  have hb := abs_le.mp hS_le
  have hpos : (0 : ℝ) < 1 + ∑' k : ℕ, pertV a B i0 e0 (k + 1) i0 * lam ^ (k + 1) := by
    linarith [hb.1]
  rw [abs_of_pos hpos]
  linarith [hb.1]

/-- **The limiting eigenvector is nonzero.**  The vacuum component is at least
`1/2` in absolute value, so the norm `∑ i, V_i(λ)²` does not vanish for
`16 β |λ| ≤ δ`. -/
theorem pertV_norm_ne (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β : ℝ) (hδ : 0 < δ) (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|)
    (hβ0 : 0 ≤ β) (hβ : ∀ i, ∑ x, |B i x| ≤ β) (lam : ℝ)
    (hlam : 16 * β * |lam| ≤ δ) :
    (∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2) ≠ 0 := by
  have hvac := pertV_vacuum_ge a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam
  intro hzero
  have hle : (∑' k, pertV a B i0 e0 k i0 * lam ^ k) ^ 2
      ≤ ∑ i, (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2 :=
    Finset.single_le_sum (f := fun i => (∑' k, pertV a B i0 e0 k i * lam ^ k) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
  rw [hzero] at hle
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (∑' k, pertV a B i0 e0 k i0 * lam ^ k) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hvac 2
    rwa [sq_abs] at h
  norm_num at hsq
  linarith

/-- **The spectral location, with no nondegeneracy hypothesis**: for
`16 β |λ| ≤ δ` the limiting eigenvector is nonzero, so the estimate of
`tsum_eigen_mem` applies without further ado. -/
theorem tsum_eigen_mem' (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 δ β α α' : ℝ) (ha0 : a i0 = e0) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ i0 → δ ≤ |a i - e0|) (hβ0 : 0 ≤ β)
    (hβ : ∀ i, ∑ x, |B i x| ≤ β) (hsym : ∀ i x, B i x = B x i)
    (hα : ∀ i, α ≤ a i) (hα' : ∀ i, a i ≤ α') (lam : ℝ) (hlam : 16 * β * |lam| ≤ δ) :
    α - |lam| * β ≤ ∑' k, pertE a B i0 e0 k * lam ^ k ∧
      ∑' k, pertE a B i0 e0 k * lam ^ k ≤ α' + |lam| * β := by
  have h4 : 4 * β * |lam| < δ := by
    have h0 : 0 ≤ β * |lam| := mul_nonneg hβ0 (abs_nonneg lam)
    nlinarith
  exact tsum_eigen_mem a B i0 e0 δ β α α' ha0 hδ hgap hβ0 hβ hsym hα hα' lam h4
    (pertV_norm_ne a B i0 e0 δ β hδ hgap hβ0 hβ lam hlam)

/-- **Comparison with a geometric majorant.**  If `|g k| ≤ c r^k` with
`0 ≤ r < 1` and `g` is absolutely summable, then `|∑' k, g k| ≤ c (1 - r)⁻¹`. -/
theorem tsum_abs_le_geom (g : ℕ → ℝ) (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : Summable (fun k => |g k|)) (hbound : ∀ k, |g k| ≤ c * r ^ k) :
    |∑' k, g k| ≤ c * (1 - r)⁻¹ := by
  have hbase : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  have hgeom : Summable (fun k : ℕ => c * r ^ k) := hbase.mul_left c
  have h1 : |∑' k, g k| ≤ ∑' k, |g k| := by
    have h := norm_tsum_le_tsum_norm (f := g) (by simpa only [Real.norm_eq_abs] using hg)
    simpa only [Real.norm_eq_abs] using h
  calc |∑' k, g k| ≤ ∑' k, |g k| := h1
    _ ≤ ∑' k, c * r ^ k := Summable.tsum_le_tsum hbound hg hgeom
    _ = c * (1 - r)⁻¹ := by
        rw [tsum_mul_left,
          tsum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])]

end YangMills
