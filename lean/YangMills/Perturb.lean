import Mathlib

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

end YangMills
