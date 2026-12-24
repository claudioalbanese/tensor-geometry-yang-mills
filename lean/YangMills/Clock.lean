import Mathlib

/-!
# YangMills.Clock

The one-plaquette clock: the truncated single-plaquette magnetic operator on
the `(2J+1)`-dimensional `j ≤ J` link space has eigenvectors
`v_k(i) = sin((i+1) k π /(n+1))` with eigenvalues
`−cos(k π/(n+1))`, `k = 1,…,n`, `n = 2J+1`.
-/

namespace YangMills

/-- The clock angle `θ_k = k π/(n+1)`. -/
noncomputable def clockAngle (n k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi / ((n : ℝ) + 1)

/-- The `k`-th clock eigenvector on `Fin n`: `i ↦ sin((i+1) θ_k)`. -/
noncomputable def clockVec (n k : ℕ) : Fin n → ℝ :=
  fun i => Real.sin (((i.val : ℝ) + 1) * clockAngle n k)

/-- The clock operator: nothing at the endpoints, `−½` on the two
neighbours of an interior site. -/
noncomputable def clockOp (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun v i =>
    -(1 / 2) * ((if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0)
      + (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0))
  map_add' := by
    intro v w
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro c v
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The eigenvalue relation for the clock. -/
theorem clock_eigenvector (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    clockOp n (clockVec n k) = (-Real.cos (clockAngle n k)) • clockVec n k := by
  have hN : ((n : ℝ) + 1) * clockAngle n k = (k : ℝ) * Real.pi := by
    unfold clockAngle
    field_simp
  have hexp : ((n : ℝ) + 1) * clockAngle n k = (k : ℝ) * Real.pi := hN
  funext i
  have hL : (if h : 0 < i.val then clockVec n k ⟨i.val - 1, by omega⟩ else 0)
      = Real.sin ((i.val : ℝ) * clockAngle n k) := by
    split_ifs with h
    · simp only [clockVec]
      congr 1
      rw [Nat.cast_sub (show 1 ≤ i.val by omega : 1 ≤ i.val)]
      ring
    · have hz : i.val = 0 := by omega
      simp [hz]
  have hR : (if h : i.val + 1 < n then clockVec n k ⟨i.val + 1, h⟩ else 0)
      = Real.sin (((i.val : ℝ) + 2) * clockAngle n k) := by
    split_ifs with h
    · simp only [clockVec]
      congr 1
      push_cast
      ring
    · have hit : i.val + 1 = n := by
        have := i.isLt; omega
      have hcast : (i.val : ℝ) + 2 = (n : ℝ) + 1 := by
        have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hit
        linarith
      rw [hcast, hN, Real.sin_nat_mul_pi]
  have hsum :
      Real.sin ((i.val : ℝ) * clockAngle n k)
        + Real.sin (((i.val : ℝ) + 2) * clockAngle n k)
      = 2 * Real.sin (((i.val : ℝ) + 1) * clockAngle n k)
          * Real.cos (clockAngle n k) := by
    have h1 : (i.val : ℝ) * clockAngle n k
        = ((i.val : ℝ) + 1) * clockAngle n k - clockAngle n k := by ring
    have h2 : ((i.val : ℝ) + 2) * clockAngle n k
        = ((i.val : ℝ) + 1) * clockAngle n k + clockAngle n k := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  have hclock : clockOp n (clockVec n k) i
      = -(1 / 2) * ((if h : 0 < i.val then clockVec n k ⟨i.val - 1, by omega⟩ else 0)
        + (if h : i.val + 1 < n then clockVec n k ⟨i.val + 1, h⟩ else 0)) := rfl
  rw [hclock, hL, hR, hsum]
  simp only [clockVec, Pi.smul_apply, smul_eq_mul]
  ring

/-- The clock angles `θ_k` lie in `(0, π]` and are strictly increasing. -/
lemma clockAngle_pos (n k : ℕ) (hk1 : 1 ≤ k) : 0 < clockAngle n k := by
  unfold clockAngle
  have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  positivity

lemma clockAngle_lt_pi (n k : ℕ) (hk2 : k ≤ n) : clockAngle n k < Real.pi := by
  unfold clockAngle
  have hk : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ h1]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hkpi : (k : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right hk (le_of_lt hpi)
  nlinarith

lemma clockAngle_lt_clockAngle (n k l : ℕ) (hkl : k < l) :
    clockAngle n k < clockAngle n l := by
  unfold clockAngle
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkl' : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
  rw [div_lt_div_iff_of_pos_right h1]
  have : (0 : ℝ) < Real.pi := Real.pi_pos
  nlinarith

/-- The clock eigenvalues are pairwise distinct. -/
theorem clock_eigenvalues_distinct {n k l : ℕ} (hk1 : 1 ≤ k) (hkl : k < l) (hl2 : l ≤ n) :
    (-Real.cos (clockAngle n k)) ≠ (-Real.cos (clockAngle n l)) := by
  intro h
  have hcos : Real.cos (clockAngle n k) = Real.cos (clockAngle n l) := by linarith
  have hpos : 0 ≤ clockAngle n k := le_of_lt (clockAngle_pos n k hk1)
  have hlt : clockAngle n k < clockAngle n l := clockAngle_lt_clockAngle n k l hkl
  have hlpi : clockAngle n l < Real.pi := clockAngle_lt_pi n l hl2
  have hle : clockAngle n l ≤ Real.pi := le_of_lt hlpi
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hpos hle hlt
  linarith


/-- The clock gap: the difference of the two lowest clock eigenvalues. -/
noncomputable def clockGap (n : ℕ) : ℝ :=
  Real.cos (clockAngle n 1) - Real.cos (clockAngle n 2)

/-- The clock gap is positive for `n ≥ 2`. -/
theorem clockGap_pos (n : ℕ) (hn : 2 ≤ n) : 0 < clockGap n := by
  unfold clockGap
  have hlt : clockAngle n 1 < clockAngle n 2 :=
    clockAngle_lt_clockAngle n 1 2 (by norm_num)
  have hpos : 0 ≤ clockAngle n 1 := le_of_lt (clockAngle_pos n 1 (by norm_num))
  have h2 : clockAngle n 2 < Real.pi := clockAngle_lt_pi n 2 hn
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hpos (le_of_lt h2) hlt
  linarith

end YangMills
