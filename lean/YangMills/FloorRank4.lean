import Mathlib
import YangMills.Floors
import YangMills.SUn

/-!
# YangMills.FloorRank4

The Casimir floor at **every** level for `F₄` (exact) and for `SU(4)`
(`eq:sn-floor`: quadratic growth with explicit constants).

## Main results

* `f4_floor_all` -- the `F₄` floor at every level `k`: `min C₂ = k²/2 + 11k/2`,
  attained at `(k,0,0,0)`;
* `su4_floor_growth` -- the `SU(4)` floor growth `½ c_G k² + c_0 k ≤ C₂` with
  `c_G = 1/4`, `c_0 = 3/2` (`c' = 1/8`, `c_min = 3/4`);
* `su4_floor_sn` -- the same `SU(4)` inequality stated in the `c' k² + 2 c_min k`
  form of `eq:sn-floor`;
* `f4_floor_growth` -- the `F₄` growth `½ c_G k² + c_0 k ≤ C₂` with `c_G = 1`,
  `c_0 = 11/2`.
-/

namespace YangMills

/-- **the `F₄` floor at every level**: `min_{p+q+s+t=k} C₂ = k²/2 + 11k/2`, attained at `(k,0,0,0)`. -/
theorem f4_floor_all (k : ℕ) :
    (∀ p q s t : ℕ, p + q + s + t = k →
      (k : ℚ) ^ 2 / 2 + 11 * (k : ℚ) / 2 ≤ c2F4 p q s t) ∧
    c2F4 k 0 0 0 = (k : ℚ) ^ 2 / 2 + 11 * (k : ℚ) / 2 := by
  constructor
  · intro p q s t h
    subst h
    rw [← sub_nonneg]
    unfold c2F4
    push_cast
    ring_nf
    positivity
  · norm_num [c2F4]
    ring

/-- **the `SU(4)` floor growth** (`eq:sn-floor`): with `c_G = 1/2` and `c_0 = 3/2`,
`½ c_G k² + c_0 k ≤ C₂` for every diagram, `k = p + q + r`. -/
theorem su4_floor_growth (p q r : ℕ) :
    (1 / 8 : ℚ) * ((p : ℚ) + q + r) ^ 2 + 3 / 2 * ((p : ℚ) + q + r)
      ≤ casimir2 (n := 4) (casimir2_su4 p q r) := by
  rw [casimir2_su4_form, ← sub_nonneg]
  ring_nf
  positivity

/-- the `SU(4)` floor in the `c' k² + 2 c_min k` form of `eq:sn-floor` with `c' = 1/8`,
`c_min = 3/4` (so `2 c_min = 3/2`, the same inequality restated). -/
theorem su4_floor_sn (p q r : ℕ) :
    (1 / 8 : ℚ) * ((p : ℚ) + q + r) ^ 2 + 3 / 2 * ((p : ℚ) + q + r)
      ≤ casimir2 (n := 4) (casimir2_su4 p q r) :=
  su4_floor_growth p q r

/-- `F₄` growth in the `½ c_G k² + c_0 k` form with `c_G = 1`, `c_0 = 11/2`. -/
theorem f4_floor_growth (p q s t : ℕ) :
    (1 / 2 : ℚ) * ((p : ℚ) + q + s + t) ^ 2 + 11 / 2 * ((p : ℚ) + q + s + t)
      ≤ c2F4 p q s t := by
  have h := (f4_floor_all (p + q + s + t)).1 p q s t rfl
  push_cast at h
  linarith [h]

end YangMills
