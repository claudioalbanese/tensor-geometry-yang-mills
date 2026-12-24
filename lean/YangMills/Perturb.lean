import Mathlib
import YangMills.LevelCut

/-!
# YangMills.Perturb

The perturbative form of item (i) of Theorem 11.1: the coefficient of `λ^k` in
the eigenvector of `A + λ B` is supported on the levels `≤ k`, and the cut at
level `L` reproduces the coefficients `e_k`, `v_k` for `k ≤ L`.

The setting is the formal eigenvalue equation `(A + λ B) v(λ) = e(λ) v(λ)`
with `A = diagonal a` read coefficient by coefficient:

* `supp_vk` -- if `e 0` is separated from the states of positive level (`A`
  diagonal), `B` raises the level by at most one and `v 0` lives on level `0`,
  then `v k` lives on levels `≤ k`;
* `series_agree` -- two solutions which agree at `λ = 0` and whose `B`'s
  differ only in entries touching a state of level `> L` have the same
  `e k` and the same `v k` on the levels `≤ L`, for `k ≤ L`.
-/

namespace YangMills

open Finset

variable {n : ℕ}

/-- **The perturbative level bound.**  Let `A = diagonal a`, let `e 0` be the
eigenvalue at `λ = 0` (separated from the states of positive level), and let
`v k`, `e k` be the coefficients of `λ^k` in a formal solution of
`(A + λ B) v(λ) = e(λ) v(λ)`:
`(a i - e 0) v (k+1) i = e (k+1) v 0 i + ∑_{m=1}^{k} e m v (k+1-m) i - (B v k) i`.
If `B` raises the level by at most one and `v 0` lives on level `0`, then
`v k` lives on levels `≤ k`. -/
theorem supp_vk (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1)
    (v : ℕ → Fin n → ℝ) (e : ℕ → ℝ)
    (hsep : ∀ i, 0 < lev i → a i ≠ e 0)
    (hv0 : ∀ i, 0 < lev i → v 0 i = 0)
    (hrec : ∀ k : ℕ, ∀ i : Fin n,
      (a i - e 0) * v (k + 1) i
        = e (k + 1) * v 0 i + (∑ m ∈ Icc 1 k, e m * v (k + 1 - m) i)
            - ∑ j, B i j * v k j) :
    ∀ k : ℕ, ∀ i : Fin n, k < lev i → v k i = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        exact hv0 i hi
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hmain := hrec k' i
        have h0 : e (k' + 1) * v 0 i = 0 := by rw [hv0 i (by omega), mul_zero]
        have hS1 : (∑ m ∈ Icc 1 k', e m * v (k' + 1 - m) i) = 0 := by
          refine Finset.sum_eq_zero (fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm2 : m ≤ k' := (Finset.mem_Icc.mp hm).2
          rw [ih (k' + 1 - m) (by omega) i (by omega), mul_zero]
        have hS2 : (∑ j, B i j * v k' j) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          by_cases hbij : B i j = 0
          · rw [hbij, zero_mul]
          · have hlev : lev i ≤ lev j + 1 := hB i j hbij
            rw [ih k' (by omega) j (by omega), mul_zero]
        rw [h0, hS1, hS2] at hmain
        simp only [zero_add, sub_zero] at hmain
        have hne : a i - e 0 ≠ 0 := sub_ne_zero.mpr (hsep i (by omega))
        exact (mul_eq_zero.mp hmain).resolve_left hne

/-- **The cut is exact through `λ^L` for the eigenvector coefficients.**  Let
`A = diagonal a` with the level-`0` state `i0` separated from the states of
positive level.  Let `(v, e)` and `(v', e')` be two formal solutions of the
eigenvalue equation with the same data at `λ = 0`, with the vacuum component
of `v` and `v'` normalised to `0` at every order `k ≥ 1`, and with `B` and
`B'` differing only in entries touching a state of level `> L` (`B' = P B P`).
Then `e k = e' k` for `k ≤ L`, and `v k = v' k` on the levels `≤ L`. -/
theorem series_agree (a : Fin n → ℝ) (B B' : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (L : ℕ) (i0 : Fin n) (e0 : ℝ)
    (h0 : lev i0 = 0) (hlev0 : ∀ i, lev i = 0 → i = i0) (ha0 : a i0 = e0)
    (hsep : ∀ i, 0 < lev i → a i ≠ e0)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1)
    (hB' : ∀ i j, B' i j ≠ 0 → lev i ≤ lev j + 1)
    (hBeq : ∀ i j, lev i ≤ L → lev j ≤ L → B' i j = B i j)
    (hBout : ∀ i j, L < lev i ∨ L < lev j → B' i j = 0)
    (v v' : ℕ → Fin n → ℝ) (e e' : ℕ → ℝ)
    (he0 : e 0 = e0) (he0' : e' 0 = e0)
    (hv0 : v 0 = v' 0)
    (hv0supp : ∀ i, 0 < lev i → v 0 i = 0)
    (hv00 : v 0 i0 ≠ 0)
    (hvnorm : ∀ k, 1 ≤ k → v k i0 = 0) (hvnorm' : ∀ k, 1 ≤ k → v' k i0 = 0)
    (hrec : ∀ k : ℕ, ∀ i : Fin n,
      (a i - e 0) * v (k + 1) i
        = e (k + 1) * v 0 i + (∑ m ∈ Icc 1 k, e m * v (k + 1 - m) i)
            - ∑ j, B i j * v k j)
    (hrec' : ∀ k : ℕ, ∀ i : Fin n,
      (a i - e' 0) * v' (k + 1) i
        = e' (k + 1) * v' 0 i + (∑ m ∈ Icc 1 k, e' m * v' (k + 1 - m) i)
            - ∑ j, B' i j * v' k j) :
    ∀ k : ℕ, k ≤ L → e k = e' k ∧ ∀ i : Fin n, lev i ≤ L → v k i = v' k i := by
  have hsup : ∀ k : ℕ, ∀ i : Fin n, k < lev i → v k i = 0 :=
    supp_vk a B lev hB v e (fun i hi => by rw [he0]; exact hsep i hi) hv0supp hrec
  have hsup' : ∀ k : ℕ, ∀ i : Fin n, k < lev i → v' k i = 0 :=
    supp_vk a B' lev hB' v' e' (fun i hi => by rw [he0']; exact hsep i hi)
      (by rw [← hv0]; exact hv0supp) hrec'
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hkL
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        exact ⟨by rw [he0, he0'], fun i _ => by rw [hv0]⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        -- agreement below `j + 1`
        have ihj : ∀ m ≤ j, e m = e' m ∧ ∀ i : Fin n, lev i ≤ L → v m i = v' m i :=
          fun m hm => ih m (by omega) (by omega)
        -- the sums `(B v j) i` agree on the cut
        have hSup : ∀ i : Fin n, lev i ≤ L → (∑ x, B i x * v j x) = (∑ x, B' i x * v' j x) := by
          intro i hi
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : lev x ≤ L
          · rw [hBeq i x hi hx, (ihj j le_rfl).2 x hx]
          · have hxL : L < lev x := by omega
            have hz1 : v j x = 0 := hsup j x (by omega)
            have hz2 : v' j x = 0 := hsup' j x (by omega)
            rw [hz1, hz2, hBout i x (Or.inr hxL)]
            simp
        -- the sums `∑ e_m v_{j+1-m}` agree on the cut
        have hT : ∀ i : Fin n, lev i ≤ L →
            (∑ m ∈ Icc 1 j, e m * v (j + 1 - m) i)
              = (∑ m ∈ Icc 1 j, e' m * v' (j + 1 - m) i) := by
          intro i hi
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm2 : m ≤ j := (Finset.mem_Icc.mp hm).2
          rw [(ihj m hm2).1, (ihj (j + 1 - m) (by omega)).2 i hi]
        -- the eigenvalue coefficients agree, from the vacuum equation
        have hestep : e (j + 1) = e' (j + 1) := by
          have hr := hrec j i0
          have hr' := hrec' j i0
          have hL0 : a i0 - e 0 = 0 := by rw [ha0, he0]; ring
          have hL0' : a i0 - e' 0 = 0 := by rw [ha0, he0']; ring
          rw [hL0, zero_mul] at hr
          rw [hL0', zero_mul] at hr'
          have hE : e (j + 1) * v 0 i0
              = (∑ x, B i0 x * v j x) - (∑ m ∈ Icc 1 j, e m * v (j + 1 - m) i0) := by
            linarith
          have hE' : e' (j + 1) * v' 0 i0
              = (∑ x, B' i0 x * v' j x)
                - (∑ m ∈ Icc 1 j, e' m * v' (j + 1 - m) i0) := by
            linarith
          have hi0L : lev i0 ≤ L := by rw [h0]; omega
          rw [← hv0, ← hSup i0 hi0L, ← hT i0 hi0L] at hE'
          have : e (j + 1) * v 0 i0 = e' (j + 1) * v 0 i0 := by rw [hE, hE']
          exact mul_right_cancel₀ hv00 this
        refine ⟨hestep, fun i hi => ?_⟩
        by_cases hiz : lev i = 0
        · have hii0 : i = i0 := hlev0 i hiz
          rw [hii0, hvnorm (j + 1) (by omega), hvnorm' (j + 1) (by omega)]
        · have hpos : 0 < lev i := by omega
          have hmul1 := hrec j i
          have hmul2 := hrec' j i
          have hv0i : v 0 i = v' 0 i := by rw [hv0]
          have heq : (a i - e 0) * v (j + 1) i = (a i - e' 0) * v' (j + 1) i := by
            rw [hmul1, hmul2, hestep, hv0i, hT i hi, hSup i hi]
          have hEE : a i - e' 0 = a i - e 0 := by rw [he0, he0']
          rw [hEE] at heq
          have hne : a i - e 0 ≠ 0 := sub_ne_zero.mpr (by rw [he0]; exact hsep i hpos)
          exact mul_left_cancel₀ hne heq

/-- **The formal solution is unique.**  With `e 0` separated from the states
of positive level, the level-`0` state `i0` simple and `v 0 i0 ≠ 0`, the
coefficients of `(A + λ B) v(λ) = e(λ) v(λ)` are determined: two solutions with
the same data at `λ = 0` and the normalisation `v k i0 = 0` (`k ≥ 1`) agree
in all orders. -/
theorem series_unique (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (i0 : Fin n) (e0 : ℝ) (hlev0 : ∀ i, lev i = 0 → i = i0)
    (ha0 : a i0 = e0) (hsep : ∀ i, 0 < lev i → a i ≠ e0)
    (v v' : ℕ → Fin n → ℝ) (e e' : ℕ → ℝ)
    (he0 : e 0 = e0) (he0' : e' 0 = e0) (hv0 : v 0 = v' 0) (hv00 : v 0 i0 ≠ 0)
    (hvnorm : ∀ k, 1 ≤ k → v k i0 = 0) (hvnorm' : ∀ k, 1 ≤ k → v' k i0 = 0)
    (hrec : ∀ k : ℕ, ∀ i : Fin n,
      (a i - e 0) * v (k + 1) i
        = e (k + 1) * v 0 i + (∑ m ∈ Icc 1 k, e m * v (k + 1 - m) i)
            - ∑ x, B i x * v k x)
    (hrec' : ∀ k : ℕ, ∀ i : Fin n,
      (a i - e' 0) * v' (k + 1) i
        = e' (k + 1) * v' 0 i + (∑ m ∈ Icc 1 k, e' m * v' (k + 1 - m) i)
            - ∑ x, B i x * v' k x) :
    ∀ k : ℕ, e k = e' k ∧ v k = v' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        exact ⟨by rw [he0, he0'], hv0⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have ihj : ∀ m ≤ j, e m = e' m ∧ v m = v' m := fun m hm => ih m (by omega)
        have hsum : ∀ i : Fin n,
            (∑ x, B i x * v j x) = (∑ x, B i x * v' j x) := by
          intro i
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [(ihj j le_rfl).2]
        have hsum' : ∀ i : Fin n,
            (∑ m ∈ Icc 1 j, e m * v (j + 1 - m) i)
              = (∑ m ∈ Icc 1 j, e' m * v' (j + 1 - m) i) := by
          intro i
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm2 : m ≤ j := (Finset.mem_Icc.mp hm).2
          rw [(ihj m hm2).1, congrFun (ihj (j + 1 - m) (by omega)).2 i]
        have hestep : e (j + 1) = e' (j + 1) := by
          have hr := hrec j i0
          have hr' := hrec' j i0
          have hL0 : a i0 - e 0 = 0 := by rw [ha0, he0]; ring
          have hL0' : a i0 - e' 0 = 0 := by rw [ha0, he0']; ring
          rw [hL0, zero_mul] at hr
          rw [hL0', zero_mul] at hr'
          rw [← hv0, ← hsum i0, ← hsum' i0] at hr'
          have h2 : e (j + 1) * v 0 i0 = e' (j + 1) * v 0 i0 := by linarith
          exact mul_right_cancel₀ hv00 h2
        refine ⟨hestep, funext fun i => ?_⟩
        by_cases hiz : lev i = 0
        · have hii0 : i = i0 := hlev0 i hiz
          rw [hii0, hvnorm (j + 1) (by omega), hvnorm' (j + 1) (by omega)]
        · have hpos : 0 < lev i := by omega
          have hm1 := hrec j i
          have hm2' := hrec' j i
          have hv0i : v 0 i = v' 0 i := congrFun hv0 i
          have heq : (a i - e 0) * v (j + 1) i = (a i - e' 0) * v' (j + 1) i := by
            rw [hm1, hm2', hestep, hv0i, hsum' i, hsum i]
          have hEE : a i - e' 0 = a i - e 0 := by rw [he0, he0']
          rw [hEE] at heq
          have hne : a i - e 0 ≠ 0 := sub_ne_zero.mpr (by rw [he0]; exact hsep i hpos)
          exact mul_left_cancel₀ hne heq

/-! ### Existence of the formal solution -/

/-- The state of the recursion: the coefficients of `λ^m` computed so far, for
`A = diagonal a`, `B`, the vacuum `i0` and its eigenvalue `e0`.  At stage `k`
the values at the indices `≤ k` are the coefficients `v m`, `e m`. -/
noncomputable def pertState (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) : ℕ → (ℕ → Fin n → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ i => if i = i0 then (1 : ℝ) else 0, fun _ => e0)
  | k + 1 =>
      let v := (pertState a B i0 e0 k).1
      let e := (pertState a B i0 e0 k).2
      let ek : ℝ := (∑ x, B i0 x * v k x) - ∑ m ∈ Icc 1 k, e m * v (k + 1 - m) i0
      let vk : Fin n → ℝ := fun i =>
        if i = i0 then 0
        else (ek * v 0 i + ∑ m ∈ Icc 1 k, e m * v (k + 1 - m) i
              - ∑ x, B i x * v k x) / (a i - e0)
      (Function.update v (k + 1) vk, Function.update e (k + 1) ek)

/-- The coefficient of `λ^k` in the eigenvector. -/
noncomputable def pertV (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (k : ℕ) : Fin n → ℝ :=
  (pertState a B i0 e0 k).1 k

/-- The coefficient of `λ^k` in the eigenvalue. -/
noncomputable def pertE (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (k : ℕ) : ℝ :=
  (pertState a B i0 e0 k).2 k

theorem pertE_zero (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) : pertE a B i0 e0 0 = e0 := rfl

theorem pertV_zero (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) :
    pertV a B i0 e0 0 = fun i => if i = i0 then (1 : ℝ) else 0 := rfl

/-- At stage `k` the state holds the coefficients `pertV`, `pertE` up to `k`. -/
theorem pertState_value (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) :
    ∀ (k m : ℕ), m ≤ k →
      (pertState a B i0 e0 k).1 m = pertV a B i0 e0 m ∧
        (pertState a B i0 e0 k).2 m = pertE a B i0 e0 m := by
  intro k
  induction k with
  | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨rfl, rfl⟩
  | succ k ih =>
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with h | h
      · subst h
        exact ⟨rfl, rfl⟩
      · have hmk : m ≤ k := by omega
        obtain ⟨h1, h2⟩ := ih m hmk
        have hne : (k + 1) ≠ m := by omega
        constructor
        · have step : (pertState a B i0 e0 (k + 1)).1 m
              = (pertState a B i0 e0 k).1 m := by
            simp only [pertState]
            exact Function.update_of_ne (Ne.symm hne) _ _
          rw [step, h1]
        · have step : (pertState a B i0 e0 (k + 1)).2 m
              = (pertState a B i0 e0 k).2 m := by
            simp only [pertState]
            exact Function.update_of_ne (Ne.symm hne) _ _
          rw [step, h2]

/-- The recursion step, in the state. -/
theorem pertV_succ (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (k : ℕ) :
    pertV a B i0 e0 (k + 1) = fun i =>
      if i = i0 then 0
      else (((∑ x, B i0 x * pertV a B i0 e0 k x)
              - ∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i0)
            * pertV a B i0 e0 0 i
          + ∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i
          - ∑ x, B i x * pertV a B i0 e0 k x) / (a i - e0) := by
  have hv : ∀ (m : ℕ), m ≤ k → (pertState a B i0 e0 k).1 m = pertV a B i0 e0 m :=
    fun m hm => (pertState_value a B i0 e0 k m hm).1
  have he : ∀ (m : ℕ), m ≤ k → (pertState a B i0 e0 k).2 m = pertE a B i0 e0 m :=
    fun m hm => (pertState_value a B i0 e0 k m hm).2
  have hS1 : (∑ x, B i0 x * (pertState a B i0 e0 k).1 k x)
      = ∑ x, B i0 x * pertV a B i0 e0 k x := by rw [hv k le_rfl]
  have hS2 : (∑ m ∈ Icc 1 k, (pertState a B i0 e0 k).2 m
        * (pertState a B i0 e0 k).1 (k + 1 - m) i0)
      = ∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i0 := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ k := (Finset.mem_Icc.mp hm).2
    rw [he m hm2, hv (k + 1 - m) (by omega)]
  have hS3 : ∀ i, (∑ m ∈ Icc 1 k, (pertState a B i0 e0 k).2 m
        * (pertState a B i0 e0 k).1 (k + 1 - m) i)
      = ∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i := by
    intro i
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ k := (Finset.mem_Icc.mp hm).2
    rw [he m hm2, hv (k + 1 - m) (by omega)]
  funext i
  by_cases hii : i = i0
  · simp [pertV, pertState, hii]
  · have hL : pertV a B i0 e0 (k + 1) i
        = (((∑ x, B i0 x * (pertState a B i0 e0 k).1 k x)
              - ∑ m ∈ Icc 1 k, (pertState a B i0 e0 k).2 m
                  * (pertState a B i0 e0 k).1 (k + 1 - m) i0)
            * (pertState a B i0 e0 k).1 0 i
          + ∑ m ∈ Icc 1 k, (pertState a B i0 e0 k).2 m
              * (pertState a B i0 e0 k).1 (k + 1 - m) i
          - ∑ x, B i x * (pertState a B i0 e0 k).1 k x) / (a i - e0) := by
      simp [pertV, pertState, hii]
    rw [hL, hS1, hS2, hS3 i, ← hv 0 (by omega), ← hv k le_rfl]
    simp only [hii, ↓reduceIte]

/-- The recursion step, for the eigenvalue coefficient. -/
theorem pertE_succ (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (k : ℕ) :
    pertE a B i0 e0 (k + 1)
      = (∑ x, B i0 x * pertV a B i0 e0 k x)
        - ∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i0 := by
  have hv : ∀ (m : ℕ), m ≤ k → (pertState a B i0 e0 k).1 m = pertV a B i0 e0 m :=
    fun m hm => (pertState_value a B i0 e0 k m hm).1
  have he : ∀ (m : ℕ), m ≤ k → (pertState a B i0 e0 k).2 m = pertE a B i0 e0 m :=
    fun m hm => (pertState_value a B i0 e0 k m hm).2
  have hL : pertE a B i0 e0 (k + 1)
      = (∑ x, B i0 x * (pertState a B i0 e0 k).1 k x)
        - ∑ m ∈ Icc 1 k, (pertState a B i0 e0 k).2 m
            * (pertState a B i0 e0 k).1 (k + 1 - m) i0 := by
    simp [pertE, pertState]
  have hS1 : (∑ x, B i0 x * (pertState a B i0 e0 k).1 k x)
      = ∑ x, B i0 x * pertV a B i0 e0 k x := by rw [hv k le_rfl]
  have hS2 : (∑ m ∈ Icc 1 k, (pertState a B i0 e0 k).2 m
        * (pertState a B i0 e0 k).1 (k + 1 - m) i0)
      = ∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i0 := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ k := (Finset.mem_Icc.mp hm).2
    rw [he m hm2, hv (k + 1 - m) (by omega)]
  rw [hL, hS1, hS2]

/-- The constructed coefficients solve the eigenvalue equation. -/
theorem pert_rec (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (hne : ∀ i, i ≠ i0 → a i ≠ e0) (k : ℕ) (i : Fin n) :
    (a i - e0) * pertV a B i0 e0 (k + 1) i
      = pertE a B i0 e0 (k + 1) * pertV a B i0 e0 0 i
        + (∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k + 1 - m) i)
        - ∑ x, B i x * pertV a B i0 e0 k x := by
  by_cases hii : i = i0
  · subst hii
    have hv0 : pertV a B i e0 0 i = 1 := by simp [pertV_zero]
    have h0 : pertV a B i e0 (k + 1) i = 0 := by
      rw [pertV_succ]
      simp
    rw [h0, mul_zero, pertE_succ, hv0, mul_one]
    ring
  · have hb : a i - e0 ≠ 0 := sub_ne_zero.mpr (hne i hii)
    rw [pertV_succ]
    simp only [hii, ↓reduceIte]
    rw [pertE_succ, mul_div_cancel₀ _ hb]

/-- The vacuum component of `pertV` vanishes at every positive order. -/
theorem pertV_succ_i0 (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (k : ℕ) : pertV a B i0 e0 (k + 1) i0 = 0 := by
  rw [pertV_succ]
  simp

/-- **The cut computes the eigenvalue coefficients through `λ^L`.**  With
`A = diagonal a`, `e0 = a i0` the eigenvalue at the simple level-`0` state
`i0` and `B` raising the level by at most one, the coefficient `e k` of the
formal eigenvalue branch at the vacuum is unchanged when `B` is compressed
to the levels `≤ L`, for `k ≤ L`. -/
theorem pertE_cut (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (L : ℕ) (i0 : Fin n) (h0 : lev i0 = 0) (hlev0 : ∀ i, lev i = 0 → i = i0)
    (hsep : ∀ i, 0 < lev i → a i ≠ a i0)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1) :
    ∀ k : ℕ, k ≤ L →
      pertE a B i0 (a i0) k
        = pertE a (levProj lev L * B * levProj lev L) i0 (a i0) k := by
  have hne : ∀ i, i ≠ i0 → a i ≠ a i0 := by
    intro i hii
    have hpos : 0 < lev i := by
      have : lev i ≠ 0 := fun h => hii (hlev0 i h)
      omega
    exact hsep i hpos
  obtain ⟨hBstep, hBeq, hBout⟩ := cut_spec B lev L hB
  have hrecB : ∀ k : ℕ, ∀ i : Fin n,
      (a i - pertE a B i0 (a i0) 0) * pertV a B i0 (a i0) (k + 1) i
        = pertE a B i0 (a i0) (k + 1) * pertV a B i0 (a i0) 0 i
          + (∑ m ∈ Icc 1 k, pertE a B i0 (a i0) m * pertV a B i0 (a i0) (k + 1 - m) i)
          - ∑ x, B i x * pertV a B i0 (a i0) k x := by
    intro k i
    rw [pertE_zero]
    exact pert_rec a B i0 (a i0) hne k i
  have hrecB' : ∀ k : ℕ, ∀ i : Fin n,
      (a i - pertE a (levProj lev L * B * levProj lev L) i0 (a i0) 0)
          * pertV a (levProj lev L * B * levProj lev L) i0 (a i0) (k + 1) i
        = pertE a (levProj lev L * B * levProj lev L) i0 (a i0) (k + 1)
            * pertV a (levProj lev L * B * levProj lev L) i0 (a i0) 0 i
          + (∑ m ∈ Icc 1 k, pertE a (levProj lev L * B * levProj lev L) i0 (a i0) m
              * pertV a (levProj lev L * B * levProj lev L) i0 (a i0) (k + 1 - m) i)
          - ∑ x, (levProj lev L * B * levProj lev L) i x
              * pertV a (levProj lev L * B * levProj lev L) i0 (a i0) k x := by
    intro k i
    rw [pertE_zero]
    exact pert_rec a (levProj lev L * B * levProj lev L) i0 (a i0) hne k i
  have hmain := series_agree a B (levProj lev L * B * levProj lev L) lev L i0 (a i0)
    h0 hlev0 rfl hsep hB hBstep hBeq hBout
    (pertV a B i0 (a i0)) (pertV a (levProj lev L * B * levProj lev L) i0 (a i0))
    (pertE a B i0 (a i0)) (pertE a (levProj lev L * B * levProj lev L) i0 (a i0))
    (pertE_zero a B i0 (a i0)) (pertE_zero a _ i0 (a i0))
    (by rw [pertV_zero, pertV_zero])
    (by
      intro i hi
      rw [pertV_zero]
      have hii : i ≠ i0 := by
        intro h; rw [h, h0] at hi; omega
      simp [hii])
    (by rw [pertV_zero]; simp)
    (by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact pertV_succ_i0 a B i0 (a i0) j)
    (by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact pertV_succ_i0 a (levProj lev L * B * levProj lev L) i0 (a i0) j)
    hrecB hrecB'
  intro k hk
  exact (hmain k hk).1

/-! ### The low orders and the order-by-order equation -/

/-- The action of `B` on the vacuum vector. -/
theorem sum_pertV_zero (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (i : Fin n) :
    ∑ x, B i x * pertV a B i0 e0 0 x = B i i0 := by
  rw [pertV_zero]
  simp

/-- The first eigenvalue coefficient: `e₁ = B_{i₀i₀}`. -/
theorem pertE_one (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) : pertE a B i0 e0 1 = B i0 i0 := by
  rw [pertE_succ]
  have hI : (Icc 1 0 : Finset ℕ) = ∅ := by simp
  rw [hI, Finset.sum_empty, sub_zero, sum_pertV_zero]

/-- The first eigenvector coefficient: for `i ≠ i₀`,
`v₁(i) = -B_{i i₀}/(a_i - e₀)`. -/
theorem pertV_one (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (i : Fin n) :
    pertV a B i0 e0 1 i = if i = i0 then 0 else -(B i i0) / (a i - e0) := by
  rw [pertV_succ]
  by_cases hii : i = i0
  · simp [hii]
  · simp only [hii, ↓reduceIte]
    have hI : (Icc 1 0 : Finset ℕ) = ∅ := by simp
    have h0 : pertV a B i0 e0 0 i = 0 := by
      rw [pertV_zero]
      simp [hii]
    rw [hI, Finset.sum_empty, Finset.sum_empty, sub_zero, h0, mul_zero, zero_add,
      sum_pertV_zero, zero_sub]

/-- The second-order coefficient: `e₂ = -∑_{x≠i₀} B_{i₀x}B_{x i₀}/(a_x - e₀)`. -/
theorem pertE_two (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) :
    pertE a B i0 e0 2
      = - ∑ x ∈ Finset.univ.erase i0, B i0 x * B x i0 / (a x - e0) := by
  have hstep := pertE_succ a B i0 e0 1
  have hI : (Icc 1 1 : Finset ℕ) = {1} := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [show (2 : ℕ) = 1 + 1 from rfl, hstep, hI, Finset.sum_singleton]
  have h1 : pertV a B i0 e0 1 i0 = 0 := pertV_succ_i0 a B i0 e0 0
  rw [show (1 : ℕ) + 1 - 1 = 1 from rfl, h1, mul_zero, sub_zero]
  -- expand `pertV 1`
  have hsum : (∑ x, B i0 x * pertV a B i0 e0 1 x)
      = ∑ x, (if x = i0 then (0 : ℝ) else -(B i0 x * B x i0 / (a x - e0))) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [pertV_one]
    by_cases hx : x = i0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      field_simp
  rw [hsum]
  have hstep2 : (∑ x : Fin n,
        (if x = i0 then (0 : ℝ) else -(B i0 x * B x i0 / (a x - e0))))
      = ∑ x : Fin n,
        (if ¬ x = i0 then -(B i0 x * B x i0 / (a x - e0)) else 0) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x = i0 <;> simp [hx]
  rw [hstep2, ← Finset.sum_filter]
  have hfil : Finset.univ.filter (fun x : Fin n => ¬ x = i0) = Finset.univ.erase i0 := by
    ext x
    simp [Finset.mem_filter, Finset.mem_erase, and_comm]
  rw [hfil, Finset.sum_neg_distrib]

/-- **The equation at order `k ≥ 1`**: `(A + λ B) v = e v` holds coefficient by
coefficient for the constructed series. -/
theorem pert_order (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n) (e0 : ℝ)
    (hne : ∀ i, i ≠ i0 → a i ≠ e0) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    a i * pertV a B i0 e0 k i + ∑ x, B i x * pertV a B i0 e0 (k - 1) x
      = pertE a B i0 e0 0 * pertV a B i0 e0 k i
        + ∑ m ∈ Icc 1 k, pertE a B i0 e0 m * pertV a B i0 e0 (k - m) i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : j + 1 - 1 = j := by omega
  rw [h1]
  have hr := pert_rec a B i0 e0 hne j i
  have hsplit :
      (∑ m ∈ Icc 1 (j + 1), pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i)
        = (∑ m ∈ Icc 1 j, pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i)
          + pertE a B i0 e0 (j + 1) * pertV a B i0 e0 (j + 1 - (j + 1)) i := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
  rw [hsplit, show j + 1 - (j + 1) = 0 by omega, pertE_zero]
  linarith

/-! ### The evenness of the series when a sign grading exists -/

/-- **Sign grading for the perturbative series.**  If the states carry signs
`s` with `s i0 ≠ 0` and `B` flips the sign on its nonzero entries, then the
constructed coefficients respect the grading: `v k` is supported on the sign
`(-1)^k s i0`, and the eigenvalue coefficients vanish at odd order.  This is
the `SU(2)` toggle parity (`coefMat_parity`) at the level of the formal
eigenvalue branch. -/
theorem pert_sign_grading (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i0 : Fin n) (e0 : ℝ) (hne : ∀ i, i ≠ i0 → a i ≠ e0)
    (s : Fin n → ℝ) (hs : s i0 ≠ 0) (hB : ∀ i j, B i j ≠ 0 → s i = - s j) :
    (∀ k i, pertV a B i0 e0 k i ≠ 0 → s i = s i0 * (-1) ^ k) ∧
      (∀ k, Odd k → pertE a B i0 e0 k = 0) := by
  have key : ∀ k, (∀ i, pertV a B i0 e0 k i ≠ 0 → s i = s i0 * (-1) ^ k) ∧
      (Odd k → pertE a B i0 e0 k = 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hP1 : ∀ m < k, ∀ i, pertV a B i0 e0 m i ≠ 0 → s i = s i0 * (-1) ^ m :=
        fun m hm i hi => (ih m hm).1 i hi
      have hP2 : ∀ m < k, Odd m → pertE a B i0 e0 m = 0 :=
        fun m hm hodd => (ih m hm).2 hodd
      constructor
      · -- the support of `v k`
        intro i hvi
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          have hv0 : pertV a B i0 e0 0 i = if i = i0 then (1 : ℝ) else 0 :=
            congrFun (pertV_zero a B i0 e0) i
          rw [hv0] at hvi
          have hii : i = i0 := by
            by_contra h
            simp [h] at hvi
          rw [hii]
          simp
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          by_cases hii : i = i0
          · refine absurd ?_ hvi
            rw [hii]
            exact pertV_succ_i0 a B i0 e0 j
          have hb : a i - e0 ≠ 0 := sub_ne_zero.mpr (hne i hii)
          have hv0i : pertV a B i0 e0 0 i = 0 := by
            rw [pertV_zero]
            simp [hii]
          have hr := pert_rec a B i0 e0 hne j i
          set A := ∑ m ∈ Icc 1 j, pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i with hA
          set Bs := ∑ x, B i x * pertV a B i0 e0 j x with hBs
          have hTne : A - Bs ≠ 0 := by
            intro h0
            have hzero : (a i - e0) * pertV a B i0 e0 (j + 1) i = 0 := by
              rw [hr, hv0i, mul_zero, zero_add]
              exact h0
            rcases mul_eq_zero.mp hzero with h | h
            · exact hb h
            · exact hvi h
          rcases eq_or_ne A 0 with hA0 | hA0
          · rcases eq_or_ne Bs 0 with hB0 | hB0
            · exact absurd (by rw [hA0, hB0, sub_zero]) hTne
            · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB0
              have hBi : B i x ≠ 0 := left_ne_zero_of_mul hx
              have hvj : pertV a B i0 e0 j x ≠ 0 := right_ne_zero_of_mul hx
              have h1 : s x = s i0 * (-1) ^ j := hP1 j (by omega) x hvj
              have h2 : s i = - s x := hB i x hBi
              rw [h2, h1, pow_succ]
              ring
          · obtain ⟨m, hm, hmnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA0
            have hEm : pertE a B i0 e0 m ≠ 0 := left_ne_zero_of_mul hmnz
            have hVm : pertV a B i0 e0 (j + 1 - m) i ≠ 0 := right_ne_zero_of_mul hmnz
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hm2 : m ≤ j := (Finset.mem_Icc.mp hm).2
            have h1 : s i = s i0 * (-1) ^ (j + 1 - m) := hP1 (j + 1 - m) (by omega) i hVm
            have hmev : Even m :=
              Nat.not_odd_iff_even.mp (fun hodd => hEm (hP2 m (by omega) hodd))
            have hsplit : (-1 : ℝ) ^ (j + 1) = (-1) ^ (j + 1 - m) * (-1) ^ m := by
              rw [← pow_add]
              congr 1
              omega
            rw [h1, hsplit, hmev.neg_one_pow, mul_one]
      · -- `e k = 0` at odd `k`
        intro hodd
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          exact absurd hodd (by simp)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hoddj : Odd (j + 1) := hodd
          have hsum1 : (∑ x, B i0 x * pertV a B i0 e0 j x) = 0 := by
            refine Finset.sum_eq_zero (fun x _ => ?_)
            by_cases hBx : B i0 x = 0
            · rw [hBx, zero_mul]
            · by_cases hvx : pertV a B i0 e0 j x = 0
              · rw [hvx, mul_zero]
              · exfalso
                have h1 : s x = s i0 * (-1) ^ j := hP1 j (by omega) x hvx
                have h2 : s i0 = - s x := hB i0 x hBx
                have h2' : s i0 = - (s i0 * (-1) ^ j) := by
                  rw [← h1, h2]
                have hp : (-1 : ℝ) ^ (j + 1) = - ((-1) ^ j) := by rw [pow_succ]; ring
                have h3 : s i0 * (-1) ^ (j + 1) = s i0 := by
                  rw [hp, mul_neg, ← h2']
                rw [hoddj.neg_one_pow] at h3
                have h3' : s i0 * (-1) = s i0 * 1 := by rw [mul_one]; exact h3
                have hcontra := mul_left_cancel₀ hs h3'
                norm_num at hcontra
          have hsum2 :
              (∑ m ∈ Icc 1 j, pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i0) = 0 := by
            refine Finset.sum_eq_zero (fun m hm => ?_)
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hm2 : m ≤ j := (Finset.mem_Icc.mp hm).2
            by_cases hEm : pertE a B i0 e0 m = 0
            · rw [hEm, zero_mul]
            · by_cases hVm : pertV a B i0 e0 (j + 1 - m) i0 = 0
              · rw [hVm, mul_zero]
              · exfalso
                have hmev : Even m :=
                  Nat.not_odd_iff_even.mp (fun hodd' => hEm (hP2 m (by omega) hodd'))
                have hVp : s i0 = s i0 * (-1) ^ (j + 1 - m) :=
                  hP1 (j + 1 - m) (by omega) i0 hVm
                have hp1 : (-1 : ℝ) ^ (j + 1 - m) = 1 := by
                  have h2 : s i0 * 1 = s i0 * (-1) ^ (j + 1 - m) := by
                    rw [mul_one]
                    exact hVp
                  exact (mul_left_cancel₀ hs h2).symm
                have hp2 : (-1 : ℝ) ^ m = 1 := hmev.neg_one_pow
                have hp3 : (-1 : ℝ) ^ (j + 1) = -1 := hoddj.neg_one_pow
                have hcomb : (-1 : ℝ) ^ (j + 1) = (-1) ^ (j + 1 - m) * (-1) ^ m := by
                  rw [← pow_add]
                  congr 1
                  omega
                rw [hcomb, hp1, hp2, one_mul] at hp3
                norm_num at hp3
          rw [pertE_succ, hsum1, hsum2, sub_zero]
  exact ⟨fun k => (key k).1, fun k => (key k).2⟩

/-! ### Homogeneity in the perturbing matrix -/

/-- **The coefficients are homogeneous in `B`.**  Under `B ↦ c B` the eigenvalue
coefficient `e k` scales by `c^k`, and so does the eigenvector coefficient
`v k`.  In particular a vanishing perturbation has no higher coefficients: the
series starts at `e 0 = e_0`, `v 0 = delta`. -/
theorem pert_scale (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 c : ℝ) :
    (∀ k, pertE a (c • B) i0 e0 k = c ^ k * pertE a B i0 e0 k) ∧
      (∀ k, pertV a (c • B) i0 e0 k = c ^ k • pertV a B i0 e0 k) := by
  have hEV : ∀ k, pertE a (c • B) i0 e0 k = c ^ k * pertE a B i0 e0 k ∧
      pertV a (c • B) i0 e0 k = c ^ k • pertV a B i0 e0 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        refine ⟨by simp [pertE_zero], ?_⟩
        rw [pertV_zero, pertV_zero]
        funext i
        simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hE : ∀ m < j + 1, pertE a (c • B) i0 e0 m = c ^ m * pertE a B i0 e0 m :=
          fun m hm => (ih m hm).1
        have hV : ∀ m < j + 1, pertV a (c • B) i0 e0 m = c ^ m • pertV a B i0 e0 m :=
          fun m hm => (ih m hm).2
        have hScol : ∀ i : Fin n,
            (∑ x, (c • B) i x * pertV a (c • B) i0 e0 j x)
              = c ^ (j + 1) * ∑ x, B i x * pertV a B i0 e0 j x := by
          intro i
          have hterm : ∀ x, (c • B) i x * pertV a (c • B) i0 e0 j x
              = c ^ (j + 1) * (B i x * pertV a B i0 e0 j x) := by
            intro x
            simp only [hV j (by omega), Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
            rw [pow_succ]
            ring
          rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
        have hSser : ∀ i : Fin n,
            (∑ m ∈ Icc 1 j, pertE a (c • B) i0 e0 m
                * pertV a (c • B) i0 e0 (j + 1 - m) i)
              = c ^ (j + 1) * ∑ m ∈ Icc 1 j, pertE a B i0 e0 m
                  * pertV a B i0 e0 (j + 1 - m) i := by
          intro i
          have hterm : ∀ m ∈ Icc 1 j,
              pertE a (c • B) i0 e0 m * pertV a (c • B) i0 e0 (j + 1 - m) i
                = c ^ (j + 1)
                    * (pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i) := by
            intro m hm
            obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
            simp only [hE m (by omega), hV (j + 1 - m) (by omega), Pi.smul_apply,
              smul_eq_mul]
            rw [show c ^ m * pertE a B i0 e0 m
                  * (c ^ (j + 1 - m) * pertV a B i0 e0 (j + 1 - m) i)
                = (c ^ m * c ^ (j + 1 - m))
                    * (pertE a B i0 e0 m * pertV a B i0 e0 (j + 1 - m) i) by ring]
            rw [← pow_add, show m + (j + 1 - m) = j + 1 by omega]
          rw [Finset.sum_congr rfl (fun m hm => hterm m hm), ← Finset.mul_sum]
        constructor
        · -- the eigenvalue coefficient
          have h1 := pertE_succ a (c • B) i0 e0 j
          have h2 := pertE_succ a B i0 e0 j
          rw [h1, h2, hScol i0, hSser i0, mul_sub]
        · -- the eigenvector coefficient
          have h1 := pertV_succ a (c • B) i0 e0 j
          have h2 := pertV_succ a B i0 e0 j
          rw [h1, h2]
          funext i
          by_cases hii : i = i0
          · simp [hii]
          · simp only [hii, ↓reduceIte]
            have hv0 : pertV a (c • B) i0 e0 0 = pertV a B i0 e0 0 := by
              rw [hV 0 (by omega)]
              simp
            rw [hv0, hScol i0, hSser i0, hSser i, hScol i]
            simp only [Pi.smul_apply, smul_eq_mul, hii, ↓reduceIte, pow_succ]
            ring
  exact ⟨fun k => (hEV k).1, fun k => (hEV k).2⟩

/-- A vanishing perturbation has no higher coefficients. -/
theorem pertE_smul_zero (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 : ℝ) (k : ℕ) (hk : k ≠ 0) : pertE a ((0 : ℝ) • B) i0 e0 k = 0 := by
  rw [(pert_scale a B i0 e0 0).1 k, zero_pow hk, zero_mul]

/-- A vanishing perturbation has no higher coefficients, for `v`. -/
theorem pertV_smul_zero (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i0 : Fin n)
    (e0 : ℝ) (k : ℕ) (hk : k ≠ 0) : pertV a ((0 : ℝ) • B) i0 e0 k = 0 := by
  rw [(pert_scale a B i0 e0 0).2 k, zero_pow hk, zero_smul]

end YangMills
