import Mathlib

/-!
# YangMills.SUn

The structural statements about the grading and the Casimir of `SU(n)`
(§"Removing the `j` cut" and the main theorem of the note):

* `rowLen`, `level`, `boxes`, `casimir2` -- the row lengths, the level
  `d(λ) = ∑ pᵢ`, the box count `|λ|`, and the quadratic Casimir
  `C₂(λ) = ½∑ᵢ ℓᵢ(ℓᵢ+n+1−2i) − |λ|²/(2n)`;
* `level_eq_firstRow` -- `d(λ)` (the number of columns) is the first row
  length `ℓ₁`, i.e. the sum of the Dynkin labels;
* `casimir2_sl2` -- at `n = 2`, `C₂ = d(d+2)/4`;
* `casimir2_su3` -- at `n = 3`, `C₂ = (p²+q²+pq)/3 + p + q`;
* `su3_three_threebar`, `su3_six_eight` -- the Casimir is *not* monotone
  along fusion: `C₂(3) = C₂(3̄)` and `C₂(6) > C₂(8)`;
* `su3_floor_even`, `su3_floor_odd` -- the floor of `C₂` at fixed level `k`
  for `SU(3)`, and `su4_floor_*` for `SU(4)` at `k = 1,2,3,4`;
* `su2_ramp` -- the arithmetic price `(2k+1)/8` of the `k`-th step of the
  `SU(2)` ladder.
-/

namespace YangMills

/-! ### The data of a Young diagram -/

/-- Row lengths `ℓᵢ = pᵢ + ⋯ + p_{n−1}` (`ℓ_n = 0`) from the Dynkin labels
`p₁,…,p_{n−1}`. -/
def rowLen {n : ℕ} (p : Fin (n - 1) → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin (n - 1), if (i : ℕ) ≤ (j : ℕ) then p j else 0

/-- The level `d(λ)`: the number of columns, i.e. the sum of the Dynkin labels. -/
def level {n : ℕ} (p : Fin (n - 1) → ℕ) : ℕ := ∑ i : Fin (n - 1), p i

/-- The box count `|λ|`. -/
def boxes {n : ℕ} (p : Fin (n - 1) → ℕ) : ℕ := ∑ i : Fin n, rowLen p i

/-- The quadratic Casimir `C₂(λ) = ½∑ᵢ ℓᵢ(ℓᵢ + n + 1 − 2i) − |λ|²/(2n)`,
`A = ½∑_ℓ C₂(λ_ℓ)`. -/
def casimir2 {n : ℕ} (p : Fin (n - 1) → ℕ) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin n,
      ((rowLen p i : ℚ) * ((rowLen p i : ℚ) + (n : ℚ) + 1 - 2 * (((i : ℕ) : ℚ) + 1)))
    - (boxes p : ℚ) ^ 2 / (2 * (n : ℚ))

/-! ### The level is the first row length -/

theorem level_eq_firstRow {n : ℕ} (hn : 1 ≤ n) (p : Fin (n - 1) → ℕ) :
    level p = rowLen p ⟨0, hn⟩ := by
  simp [level, rowLen]

/-! ### `SU(2)`: the Casimir, and the arithmetic price of a step -/

/-- At `n = 2` the diagram has one Dynkin label `d = 2j` and `C₂ = d(d+2)/4`. -/
theorem casimir2_sl2 (d : ℕ) :
    casimir2 (n := 2) (fun _ => d) = (d : ℚ) * ((d : ℚ) + 2) / 4 := by
  simp [casimir2, boxes, rowLen]
  ring

/-- The electric energy of a link `A(j) = ½j(j+1)`; with `j = k/2` the `k`-th
step of the ladder costs `(2k+1)/8`, an arithmetic ramp. -/
def Aelec (j : ℚ) : ℚ := j * (j + 1) / 2

theorem su2_ramp (k : ℕ) :
    Aelec ((k : ℚ) / 2) - Aelec (((k : ℚ) - 1) / 2) = (2 * (k : ℚ) + 1) / 8 := by
  unfold Aelec
  ring

/-- The partial sums of the ramp are `½j(j+1)`: the `m`-th partial sum of the
ramp from `j = 0` is `Aelec (m/2)`. -/
theorem su2_ramp_sum (m : ℕ) :
    Aelec ((m : ℚ) / 2) =
      ∑ i : Fin m, (2 * ((i : ℚ) + 1) + 1) / 8 := by
  induction m with
  | zero => simp [Aelec]
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]
      unfold Aelec
      push_cast
      ring

/-! ### `SU(3)`: the closed form, and the failure of monotonicity -/

theorem rowLen_su3_zero (p : Fin 2 → ℕ) : rowLen (n := 3) p 0 = p 0 + p 1 := by
  simp [rowLen]

theorem rowLen_su3_one (p : Fin 2 → ℕ) : rowLen (n := 3) p 1 = p 1 := by
  simp [rowLen]

theorem rowLen_su3_two (p : Fin 2 → ℕ) : rowLen (n := 3) p 2 = 0 := by
  simp [rowLen]

theorem casimir2_su3 (p : Fin 2 → ℕ) :
    casimir2 (n := 3) p =
      ((p 0 : ℚ) ^ 2 + (p 1 : ℚ) ^ 2 + (p 0 : ℚ) * (p 1 : ℚ)) / 3
        + (p 0 : ℚ) + (p 1 : ℚ) := by
  simp only [casimir2, boxes, Fin.sum_univ_three, rowLen_su3_zero,
    rowLen_su3_one, rowLen_su3_two, Nat.cast_add, Nat.cast_zero]
  norm_num
  ring

/-- The two Dynkin labels of an `SU(3)` irrep, as a function `Fin 2 → ℕ`. -/
def dyn (p q : ℕ) : Fin 2 → ℕ := ![p, q]

@[simp] theorem dyn_zero (p q : ℕ) : dyn p q 0 = p := rfl

@[simp] theorem dyn_one (p q : ℕ) : dyn p q 1 = q := rfl

/-- `C₂(3) = C₂(3̄) = 4/3`, `C₂(8) = 3`, `C₂(6) = 10/3`. -/
theorem su3_casimir_values :
    casimir2 (n := 3) (dyn 1 0) = 4 / 3 ∧
    casimir2 (n := 3) (dyn 0 1) = 4 / 3 ∧
    casimir2 (n := 3) (dyn 1 1) = 3 ∧
    casimir2 (n := 3) (dyn 2 0) = 10 / 3 := by
  simp only [casimir2_su3, dyn_zero, dyn_one]
  norm_num

/-- At `n ≥ 3` the Casimir is not monotone along fusion: `3 → 3̄` leaves it
unchanged and `6 → 8` lowers it. -/
theorem su3_not_monotone :
    casimir2 (n := 3) (dyn 1 0) = casimir2 (n := 3) (dyn 0 1) ∧
    casimir2 (n := 3) (dyn 2 0) > casimir2 (n := 3) (dyn 1 1) := by
  simp only [casimir2_su3, dyn_zero, dyn_one]
  norm_num

/-- The floor of `C₂` at level `k = 2t` for `SU(3)`: at least `t² + 2t`, and
attained at the symmetric diagram `(t,t)`. -/
theorem su3_floor_even (t : ℕ) :
    (∀ p q : ℕ, p + q = 2 * t →
      (t : ℚ) ^ 2 + 2 * t ≤ casimir2 (n := 3) (dyn p q)) ∧
    casimir2 (n := 3) (dyn t t) = (t : ℚ) ^ 2 + 2 * t := by
  constructor
  · intro p q hp
    have hk : ((2 * t : ℕ) : ℚ) = (p : ℚ) + (q : ℚ) := by exact_mod_cast hp.symm
    push_cast at hk
    rw [casimir2_su3, dyn_zero, dyn_one]
    nlinarith [sq_nonneg ((p : ℚ) - (q : ℚ))]
  · rw [casimir2_su3, dyn_zero, dyn_one]
    ring

/-- The floor of `C₂` at level `k = 2t+1` for `SU(3)`: at least
`(3k²+1)/12 + k`, and attained at `(t, t+1)`. -/
theorem su3_floor_odd (t : ℕ) :
    (∀ p q : ℕ, p + q = 2 * t + 1 →
      (3 * (2 * (t : ℚ) + 1) ^ 2 + 1) / 12 + (2 * (t : ℚ) + 1)
        ≤ casimir2 (n := 3) (dyn p q)) ∧
    casimir2 (n := 3) (dyn t (t + 1))
      = (3 * (2 * (t : ℚ) + 1) ^ 2 + 1) / 12 + (2 * (t : ℚ) + 1) := by
  constructor
  · intro p q hp
    have hk : ((2 * t + 1 : ℕ) : ℚ) = (p : ℚ) + (q : ℚ) := by exact_mod_cast hp.symm
    push_cast at hk
    have hpq : (p : ℚ) * (q : ℚ) ≤ (t : ℚ) * ((t : ℚ) + 1) := by
      rcases le_total p q with h | h
      · have hpt : p ≤ t := by omega
        have hp' : (p : ℚ) ≤ (t : ℚ) := by exact_mod_cast hpt
        have hq : (q : ℚ) = 2 * (t : ℚ) + 1 - (p : ℚ) := by linarith
        have hnn : 0 ≤ ((t : ℚ) - (p : ℚ)) * ((t : ℚ) - (p : ℚ) + 1) := by
          nlinarith [hp']
        nlinarith [hq, hnn, hp']
      · have hqt : q ≤ t := by omega
        have hq' : (q : ℚ) ≤ (t : ℚ) := by exact_mod_cast hqt
        have hp2 : (p : ℚ) = 2 * (t : ℚ) + 1 - (q : ℚ) := by linarith
        have hnn : 0 ≤ ((t : ℚ) - (q : ℚ)) * ((t : ℚ) - (q : ℚ) + 1) := by
          nlinarith [hq']
        nlinarith [hp2, hnn, hq']
    rw [casimir2_su3, dyn_zero, dyn_one]
    nlinarith [hpq, hk]
  · rw [casimir2_su3, dyn_zero, dyn_one]
    push_cast
    ring

/-! ### `SU(4)`: the floor at levels `1,2,3,4` -/

/-- `C₂` of an `SU(4)` irrep, as a function of its three Dynkin labels. -/
def casimir2_su4 (p q r : ℕ) : Fin 3 → ℕ := ![p, q, r]

@[simp] theorem su4_zero (p q r : ℕ) : casimir2_su4 p q r 0 = p := rfl
@[simp] theorem su4_one (p q r : ℕ) : casimir2_su4 p q r 1 = q := rfl
@[simp] theorem su4_two (p q r : ℕ) : casimir2_su4 p q r 2 = r := rfl

theorem rowLen_su4_zero (q : Fin 3 → ℕ) : rowLen (n := 4) q 0 = q 0 + q 1 + q 2 := by
  simp [rowLen, Fin.sum_univ_three]

theorem rowLen_su4_one (q : Fin 3 → ℕ) : rowLen (n := 4) q 1 = q 1 + q 2 := by
  simp [rowLen, Fin.sum_univ_three]

theorem rowLen_su4_two (q : Fin 3 → ℕ) : rowLen (n := 4) q 2 = q 2 := by
  simp [rowLen, Fin.sum_univ_three]

theorem rowLen_su4_three (q : Fin 3 → ℕ) : rowLen (n := 4) q 3 = 0 := by
  simp [rowLen, Fin.sum_univ_three]

theorem casimir2_su4_form (p q r : ℕ) :
    casimir2 (n := 4) (casimir2_su4 p q r) =
      (3 * (p : ℚ) ^ 2 + 4 * (q : ℚ) ^ 2 + 3 * (r : ℚ) ^ 2
          + 4 * (p : ℚ) * (q : ℚ) + 2 * (p : ℚ) * (r : ℚ) + 4 * (q : ℚ) * (r : ℚ)) / 8
        + (3 * (p : ℚ) + 4 * (q : ℚ) + 3 * (r : ℚ)) / 2 := by
  simp only [casimir2, boxes, Fin.sum_univ_four, rowLen_su4_zero, rowLen_su4_one,
    rowLen_su4_two, rowLen_su4_three, su4_zero, su4_one, su4_two]
  norm_num
  ring

/-- The floor of `C₂` at fixed level for `SU(4)`, level by level:
`15/8, 4, 55/8, 10` at `k = 1,2,3,4`. -/
theorem su4_floor_one :
    (∀ p q r : ℕ, p + q + r = 1 →
      (15 / 8 : ℚ) ≤ casimir2 (n := 4) (casimir2_su4 p q r)) ∧
    casimir2 (n := 4) (casimir2_su4 1 0 0) = 15 / 8 := by
  constructor
  · intro p q r h
    have hp : p ≤ 1 := by omega
    have hq : q ≤ 1 := by omega
    have hr : r ≤ 1 := by omega
    rw [casimir2_su4_form]
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases r
    all_goals (norm_num at h)
    all_goals norm_num
  · rw [casimir2_su4_form]; norm_num

theorem su4_floor_two :
    (∀ p q r : ℕ, p + q + r = 2 →
      (4 : ℚ) ≤ casimir2 (n := 4) (casimir2_su4 p q r)) ∧
    casimir2 (n := 4) (casimir2_su4 1 0 1) = 4 := by
  constructor
  · intro p q r h
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    have hr : r ≤ 2 := by omega
    rw [casimir2_su4_form]
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases r
    all_goals (norm_num at h)
    all_goals norm_num
  · rw [casimir2_su4_form]; norm_num

theorem su4_floor_three :
    (∀ p q r : ℕ, p + q + r = 3 →
      (55 / 8 : ℚ) ≤ casimir2 (n := 4) (casimir2_su4 p q r)) ∧
    casimir2 (n := 4) (casimir2_su4 1 0 2) = 55 / 8 := by
  constructor
  · intro p q r h
    have hp : p ≤ 3 := by omega
    have hq : q ≤ 3 := by omega
    have hr : r ≤ 3 := by omega
    rw [casimir2_su4_form]
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases r
    all_goals (norm_num at h)
    all_goals norm_num
  · rw [casimir2_su4_form]; norm_num

theorem su4_floor_four :
    (∀ p q r : ℕ, p + q + r = 4 →
      (10 : ℚ) ≤ casimir2 (n := 4) (casimir2_su4 p q r)) ∧
    casimir2 (n := 4) (casimir2_su4 2 0 2) = 10 := by
  constructor
  · intro p q r h
    have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    have hr : r ≤ 4 := by omega
    rw [casimir2_su4_form]
    interval_cases p
    all_goals interval_cases q
    all_goals interval_cases r
    all_goals (norm_num at h)
    all_goals norm_num
  · rw [casimir2_su4_form]; norm_num

end YangMills
