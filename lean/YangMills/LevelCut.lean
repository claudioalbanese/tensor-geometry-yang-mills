import Mathlib

/-!
# YangMills.LevelCut

The matrix form of the reachability bound, which is the combinatorial content
of item (i) of Theorem 11.1 (`tensor-geometry-yang-mills.tex`, §"Removing the
`j` cut"):

* `coefMat A B m k` is the coefficient of `λ^k` in `(A + λ B)^m`;
* `coefMat_level_le`: if `A` preserves the level and `B` moves it by at most
  one on its nonzero entries, then a nonzero coefficient of `λ^k` in the entry
  `(i, j)` forces `lev j ≤ lev i + k`.

Read with `i` the (level-0) vacuum state: the coefficient of `λ^k` only
connects to states of level at most `k`, so the level-`L` cut reproduces every
coefficient of order `k ≤ L`.
-/

namespace YangMills

open Matrix

/-- The coefficient of `λ^k` in `(A + λ B)^m`, as a matrix:
`coefMat A B 0 0 = 1`, `coefMat A B 0 (k+1) = 0`, and
`coefMat A B (m+1) k = coefMat A B m k * A + coefMat A B m (k-1) * B`. -/
def coefMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => coefMat A B m 0 * A
  | m + 1, k + 1 => coefMat A B m (k + 1) * A + coefMat A B m k * B

/-- The level bound: if `A` preserves the level (`A i j ≠ 0 → lev i = lev j`)
and `B` moves it by at most one, then a nonzero coefficient of `λ^k` in
`(A + λ B)^m` at the entry `(i, j)` forces `lev j ≤ lev i + k`. -/
theorem coefMat_level_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (hA : ∀ i j, A i j ≠ 0 → lev i = lev j)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1 ∧ lev j ≤ lev i + 1) :
    ∀ (m k : ℕ) (i j : Fin n), coefMat A B m k i j ≠ 0 → lev j ≤ lev i + k := by
  intro m
  induction m with
  | zero =>
      intro k i j h
      rcases k with _ | k
      · simp only [coefMat] at h
        have hij : i = j := by
          by_contra hne
          simp [hne] at h
        subst hij
        simp
      · simp [coefMat] at h
  | succ m ih =>
      intro k i j h
      rcases k with _ | k
      · -- k = 0: only `A` steps
        rw [coefMat] at h
        rw [Matrix.mul_apply] at h
        obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have hij : coefMat A B m 0 i l ≠ 0 := left_ne_zero_of_mul hl
        have hlj : A l j ≠ 0 := right_ne_zero_of_mul hl
        have h1 : lev l ≤ lev i + 0 := ih 0 i l hij
        have h2 : lev l = lev j := hA l j hlj
        omega
      · -- k+1: `A` or `B` at the last step
        have hrec : ((coefMat A B m (k + 1) * A) i j) + ((coefMat A B m k * B) i j) ≠ 0 := by
          simpa [coefMat, Matrix.add_apply] using h
        rcases eq_or_ne ((coefMat A B m (k + 1) * A) i j) 0 with hzero | hnz
        · -- the `B` term
          have hBterm : ((coefMat A B m k * B) i j) ≠ 0 := by
            intro hz
            exact hrec (by rw [hzero, hz, add_zero])
          rw [Matrix.mul_apply] at hBterm
          obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBterm
          have hil : coefMat A B m k i l ≠ 0 := left_ne_zero_of_mul hl
          have hlj : B l j ≠ 0 := right_ne_zero_of_mul hl
          have h1 : lev l ≤ lev i + k := ih k i l hil
          have h2 : lev j ≤ lev l + 1 := (hB l j hlj).2
          omega
        · -- the `A` term
          rw [Matrix.mul_apply] at hnz
          obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          have hil : coefMat A B m (k + 1) i l ≠ 0 := left_ne_zero_of_mul hl
          have hlj : A l j ≠ 0 := right_ne_zero_of_mul hl
          have h1 : lev l ≤ lev i + (k + 1) := ih (k + 1) i l hil
          have h2 : lev l = lev j := hA l j hlj
          omega

/-! ### The cut is exact through `λ^L`

Restricting `A + λ B` to the levels `≤ L` leaves every entry of every
coefficient of `λ^k`, `k ≤ L`, unchanged --- as long as the starting state has
`lev i + k ≤ L` (in particular the vacuum `lev i = 0`).
-/

/-- The `0/1` diagonal projector onto the levels `≤ L`. -/
def levProj {n : ℕ} (lev : Fin n → ℕ) (L : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if lev i ≤ L then (1 : ℝ) else 0

theorem levProj_mul_apply {n : ℕ} (lev : Fin n → ℕ) (L : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (levProj lev L * M) i j = (if lev i ≤ L then (1 : ℝ) else 0) * M i j := by
  simp [levProj, Matrix.diagonal_mul]

theorem mul_levProj_apply {n : ℕ} (lev : Fin n → ℕ) (L : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (M * levProj lev L) i j = M i j * (if lev j ≤ L then (1 : ℝ) else 0) := by
  simp [levProj, Matrix.mul_diagonal]

/-- The entry of a matrix compressed to the cut. -/
theorem cutEntry {n : ℕ} (lev : Fin n → ℕ) (L : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (levProj lev L * M * levProj lev L) i j =
      (if lev i ≤ L then (1 : ℝ) else 0) * M i j * (if lev j ≤ L then (1 : ℝ) else 0) := by
  rw [mul_levProj_apply, levProj_mul_apply]

theorem cutEntry_of_le {n : ℕ} (lev : Fin n → ℕ) (L : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (hi : lev i ≤ L) (hj : lev j ≤ L) :
    (levProj lev L * M * levProj lev L) i j = M i j := by
  simp [cutEntry, hi, hj]

theorem cutEntry_of_not_le_right {n : ℕ} (lev : Fin n → ℕ) (L : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (hj : ¬ lev j ≤ L) :
    (levProj lev L * M * levProj lev L) i j = 0 := by
  simp [cutEntry, hj]

theorem cutEntry_of_not_le_left {n : ℕ} (lev : Fin n → ℕ) (L : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (hi : ¬ lev i ≤ L) :
    (levProj lev L * M * levProj lev L) i j = 0 := by
  simp [cutEntry, hi]

/-- The compression `P B P` to the cut still raises the level by at most one,
agrees with `B` inside the cut and vanishes off it. -/
theorem cut_spec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ) (L : ℕ)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1) :
    (∀ i j, (levProj lev L * B * levProj lev L) i j ≠ 0 → lev i ≤ lev j + 1) ∧
    (∀ i j, lev i ≤ L → lev j ≤ L → (levProj lev L * B * levProj lev L) i j = B i j) ∧
    (∀ i j, L < lev i ∨ L < lev j → (levProj lev L * B * levProj lev L) i j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hB i j (fun h0 => hij (by rw [cutEntry]; simp [h0]))
  · intro i j hi hj
    exact cutEntry_of_le lev L B i j hi hj
  · intro i j h
    rcases h with h | h
    · exact cutEntry_of_not_le_left lev L B i j (by omega)
    · exact cutEntry_of_not_le_right lev L B i j (by omega)

/-- **The cut is exact through `λ^L`.**  If `A` preserves the level and `B`
moves it by at most one, then for `lev i + k ≤ L` the entry `(i, j)` of the
coefficient of `λ^k` in `(A + λ B)^m` is unchanged on compressing `A` and `B`
to the levels `≤ L`. -/
theorem coefMat_trunc {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (hA : ∀ i j, A i j ≠ 0 → lev i = lev j)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1 ∧ lev j ≤ lev i + 1) (L : ℕ) :
    ∀ (m k : ℕ) (i j : Fin n), lev i + k ≤ L →
      coefMat A B m k i j =
        coefMat (levProj lev L * A * levProj lev L)
          (levProj lev L * B * levProj lev L) m k i j := by
  intro m
  induction m with
  | zero =>
      intro k i j _
      rcases k with _ | k
      · rfl
      · simp [coefMat]
  | succ m ih =>
      intro k i j hle
      rcases k with _ | k
      · -- only an `A` step
        have h0 : lev i + 0 ≤ L := hle
        have stepL : coefMat A B (m + 1) 0 = coefMat A B m 0 * A := rfl
        have stepR : coefMat (levProj lev L * A * levProj lev L)
              (levProj lev L * B * levProj lev L) (m + 1) 0
            = coefMat (levProj lev L * A * levProj lev L)
                (levProj lev L * B * levProj lev L) m 0
              * (levProj lev L * A * levProj lev L) := rfl
        rw [stepL, stepR, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        dsimp only
        have hc : coefMat A B m 0 i l =
            coefMat (levProj lev L * A * levProj lev L)
              (levProj lev L * B * levProj lev L) m 0 i l := ih 0 i l h0
        by_cases hl : lev l ≤ L
        · by_cases hj : lev j ≤ L
          · rw [← hc, cutEntry_of_le lev L A l j hl hj]
          · rw [← hc, cutEntry_of_not_le_right lev L A l j hj, mul_zero]
            by_cases hcl : coefMat A B m 0 i l = 0
            · rw [hcl, zero_mul]
            · have hl' : lev l ≤ lev i + 0 := coefMat_level_le A B lev hA hB m 0 i l hcl
              have hAj : A l j = 0 := by
                by_contra hne
                exact hj (by rw [← hA l j hne]; omega)
              rw [hAj, mul_zero]
        · rw [cutEntry_of_not_le_left lev L A l j hl, mul_zero]
          by_cases hcl : coefMat A B m 0 i l = 0
          · rw [hcl, zero_mul]
          · exfalso
            have hl' : lev l ≤ lev i + 0 := coefMat_level_le A B lev hA hB m 0 i l hcl
            omega
      · -- `k + 1`: an `A` step or a `B` step
        have hlt : lev i + (k + 1) ≤ L := hle
        have stepL : coefMat A B (m + 1) (k + 1)
            = coefMat A B m (k + 1) * A + coefMat A B m k * B := rfl
        have stepR : coefMat (levProj lev L * A * levProj lev L)
              (levProj lev L * B * levProj lev L) (m + 1) (k + 1)
            = coefMat (levProj lev L * A * levProj lev L)
                (levProj lev L * B * levProj lev L) m (k + 1)
              * (levProj lev L * A * levProj lev L)
              + coefMat (levProj lev L * A * levProj lev L)
                  (levProj lev L * B * levProj lev L) m k
                * (levProj lev L * B * levProj lev L) := rfl
        rw [stepL, stepR, Matrix.add_apply, Matrix.mul_apply]
        congr 1
        · -- the `A` step from coefficient `k+1`
          refine Finset.sum_congr rfl (fun l _ => ?_)
          dsimp only
          have hc : coefMat A B m (k + 1) i l =
              coefMat (levProj lev L * A * levProj lev L)
                (levProj lev L * B * levProj lev L) m (k + 1) i l := ih (k + 1) i l hlt
          by_cases hl : lev l ≤ L
          · by_cases hj : lev j ≤ L
            · rw [← hc, cutEntry_of_le lev L A l j hl hj]
            · rw [← hc, cutEntry_of_not_le_right lev L A l j hj, mul_zero]
              by_cases hcl : coefMat A B m (k + 1) i l = 0
              · rw [hcl, zero_mul]
              · have hl' : lev l ≤ lev i + (k + 1) :=
                  coefMat_level_le A B lev hA hB m (k + 1) i l hcl
                have hAj : A l j = 0 := by
                  by_contra hne
                  exact hj (by rw [← hA l j hne]; omega)
                rw [hAj, mul_zero]
          · rw [cutEntry_of_not_le_left lev L A l j hl, mul_zero]
            by_cases hcl : coefMat A B m (k + 1) i l = 0
            · rw [hcl, zero_mul]
            · exfalso
              have hl' : lev l ≤ lev i + (k + 1) :=
                coefMat_level_le A B lev hA hB m (k + 1) i l hcl
              omega
        · -- the `B` step from coefficient `k`
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          have hc : coefMat A B m k i l =
              coefMat (levProj lev L * A * levProj lev L)
                (levProj lev L * B * levProj lev L) m k i l := ih k i l (by omega)
          by_cases hl : lev l ≤ L
          · by_cases hj : lev j ≤ L
            · rw [← hc, cutEntry_of_le lev L B l j hl hj]
            · rw [← hc, cutEntry_of_not_le_right lev L B l j hj, mul_zero]
              by_cases hcl : coefMat A B m k i l = 0
              · rw [hcl, zero_mul]
              · have hl' : lev l ≤ lev i + k := coefMat_level_le A B lev hA hB m k i l hcl
                have hBj : B l j = 0 := by
                  by_contra hne
                  have hstep : lev j ≤ lev l + 1 := (hB l j hne).2
                  exact hj (by omega)
                rw [hBj, mul_zero]
          · rw [cutEntry_of_not_le_left lev L B l j hl, mul_zero]
            by_cases hcl : coefMat A B m k i l = 0
            · rw [hcl, zero_mul]
            · exfalso
              have hl' : lev l ≤ lev i + k := coefMat_level_le A B lev hA hB m k i l hcl
              omega

/-! ### The series is even when a sign grading exists

At `SU(2)` the toggle parity gives a sign `σ` with `σ A σ = A` and
`σ B' σ = -B'`, and every coefficient of an odd power of `λ` vanishes
(§"Numbers for `n ≥ 3`, and what is not done").  Abstractly: if the states
carry signs `s` with `A` preserving the sign and `B` flipping it, then the
coefficient of `λ^k` connects `i` to `j` only with `s j = (-1)^k s i`.
-/

/-- **Sign grading.**  If `A` preserves the sign `s` and `B` flips it on
nonzero entries, then a nonzero coefficient of `λ^k` in `(A + λ B)^m` at
`(i, j)` forces `s j = (-1)^k s i`. -/
theorem coefMat_parity {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hA : ∀ i j, A i j ≠ 0 → s i = s j)
    (hB : ∀ i j, B i j ≠ 0 → s i = - s j) :
    ∀ (m k : ℕ) (i j : Fin n), coefMat A B m k i j ≠ 0 → s j = s i * (-1) ^ k := by
  intro m
  induction m with
  | zero =>
      intro k i j h
      rcases k with _ | k
      · simp only [coefMat] at h
        have hij : i = j := by
          by_contra hne
          simp [hne] at h
        subst hij
        simp
      · simp [coefMat] at h
  | succ m ih =>
      intro k i j h
      rcases k with _ | k
      · -- `k = 0`: only `A` steps, the sign is preserved
        rw [coefMat] at h
        rw [Matrix.mul_apply] at h
        obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have h1 : coefMat A B m 0 i l ≠ 0 := left_ne_zero_of_mul hl
        have h2 : A l j ≠ 0 := right_ne_zero_of_mul hl
        have h3 : s l = s i * (-1) ^ 0 := ih 0 i l h1
        have h4 : s l = s j := hA l j h2
        rw [h4] at h3
        simpa using h3
      · -- `k + 1`: `A` preserves, `B` flips
        have hrec : ((coefMat A B m (k + 1) * A) i j) + ((coefMat A B m k * B) i j) ≠ 0 := by
          simpa [coefMat, Matrix.add_apply] using h
        rcases eq_or_ne ((coefMat A B m (k + 1) * A) i j) 0 with hzero | hnz
        · have hBt : ((coefMat A B m k * B) i j) ≠ 0 := by
            intro hz
            exact hrec (by rw [hzero, hz, add_zero])
          rw [Matrix.mul_apply] at hBt
          obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBt
          have h1 : coefMat A B m k i l ≠ 0 := left_ne_zero_of_mul hl
          have h2 : B l j ≠ 0 := right_ne_zero_of_mul hl
          have h3 : s l = s i * (-1) ^ k := ih k i l h1
          have h4 : s l = - s j := hB l j h2
          have h5 : s j = - s l := by rw [h4]; ring
          rw [h5, h3, pow_succ]
          ring
        · rw [Matrix.mul_apply] at hnz
          obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          have h1 : coefMat A B m (k + 1) i l ≠ 0 := left_ne_zero_of_mul hl
          have h2 : A l j ≠ 0 := right_ne_zero_of_mul hl
          have h3 : s l = s i * (-1) ^ (k + 1) := ih (k + 1) i l h1
          have h4 : s l = s j := hA l j h2
          rw [h4] at h3
          exact h3

/-- **Odd coefficients of diagonal entries vanish** when a sign grading
exists: every odd power of `λ` drops out of `((A + λ B)^m)_{ii}`, and so out
of the trace. -/
theorem coefMat_diag_odd_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hA : ∀ i j, A i j ≠ 0 → s i = s j)
    (hB : ∀ i j, B i j ≠ 0 → s i = - s j)
    (hs : ∀ i, s i ≠ 0) (m k : ℕ) (hk : Odd k) (i : Fin n) :
    coefMat A B m k i i = 0 := by
  by_contra hne
  have h := coefMat_parity A B s hA hB m k i i hne
  have h1 : (-1 : ℝ) ^ k = 1 := by
    have h2 : s i * 1 = s i * (-1) ^ k := by rw [mul_one]; exact h
    exact (mul_left_cancel₀ (hs i) h2).symm
  obtain ⟨t, rfl⟩ := hk
  rw [pow_succ, pow_mul] at h1
  norm_num at h1

/-- The trace of an odd coefficient matrix vanishes when a sign grading
exists. -/
theorem trace_coefMat_odd_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hA : ∀ i j, A i j ≠ 0 → s i = s j)
    (hB : ∀ i j, B i j ≠ 0 → s i = - s j)
    (hs : ∀ i, s i ≠ 0) (m k : ℕ) (hk : Odd k) :
    ∑ i, coefMat A B m k i i = 0 :=
  Finset.sum_eq_zero (fun i _ => coefMat_diag_odd_zero A B s hA hB hs m k hk i)

/-! ### `coefMat` is the coefficient of `λ^k`

The definition of `coefMat` is justified: `coefMat A B m k` is the coefficient
of `λ^k` in `(A + λ B)^m`.
-/

theorem coefMat_zero_of_lt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (m k : ℕ), m < k → coefMat A B m k = 0 := by
  intro m
  induction m with
  | zero =>
      intro k hk
      rcases k with _ | k
      · omega
      · simp [coefMat]
  | succ m ih =>
      intro k hk
      rcases k with _ | k
      · omega
      · rw [coefMat, ih (k + 1) (by omega), ih k (by omega)]
        simp

/-- **The coefficient identity.**  `(A + λ B)^m` is the sum over `k` of `λ^k`
times `coefMat A B m k`. -/
theorem sum_coefMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (x : ℝ) :
    (A + x • B) ^ m = ∑ k ∈ Finset.range (m + 1), x ^ k • coefMat A B m k := by
  induction m with
  | zero => simp [coefMat]
  | succ m ih =>
      rw [pow_succ, ih, Matrix.sum_mul]
      have hterm : ∀ k : ℕ, x ^ k • coefMat A B m k * (A + x • B)
          = x ^ k • (coefMat A B m k * A) + x ^ (k + 1) • (coefMat A B m k * B) := by
        intro k
        rw [Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, ← pow_succ]
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (f := fun k => x ^ k • coefMat A B (m + 1) k) (n := m + 1)]
      have h0 : coefMat A B (m + 1) 0 = coefMat A B m 0 * A := rfl
      have hstep : ∀ k : ℕ, coefMat A B (m + 1) (k + 1)
          = coefMat A B m (k + 1) * A + coefMat A B m k * B := fun k => rfl
      have hsplit : (∑ k ∈ Finset.range (m + 1),
            x ^ (k + 1) • coefMat A B (m + 1) (k + 1))
          = (∑ k ∈ Finset.range (m + 1), x ^ (k + 1) • (coefMat A B m (k + 1) * A))
            + ∑ k ∈ Finset.range (m + 1), x ^ (k + 1) • (coefMat A B m k * B) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hstep k, smul_add]
      have hsum0 : (∑ k ∈ Finset.range (m + 1), x ^ k • (coefMat A B m k * A))
          = x ^ 0 • (coefMat A B m 0 * A)
            + ∑ k ∈ Finset.range (m + 1), x ^ (k + 1) • (coefMat A B m (k + 1) * A) := by
        have hA' : (∑ k ∈ Finset.range (m + 1), x ^ k • (coefMat A B m k * A))
            = (∑ k ∈ Finset.range m, x ^ (k + 1) • (coefMat A B m (k + 1) * A))
              + x ^ 0 • (coefMat A B m 0 * A) :=
          Finset.sum_range_succ' (f := fun k : ℕ => x ^ k • (coefMat A B m k * A)) m
        have hA'' : (∑ k ∈ Finset.range m, x ^ (k + 1) • (coefMat A B m (k + 1) * A))
            = ∑ k ∈ Finset.range (m + 1), x ^ (k + 1) • (coefMat A B m (k + 1) * A) := by
          refine Finset.sum_subset (Finset.range_mono (Nat.le_succ m)) ?_
          intro k hk hkn
          simp only [Finset.mem_range] at hk hkn
          have hkm : k = m := by omega
          rw [hkm, coefMat_zero_of_lt A B m (m + 1) (by omega)]
          simp
        rw [hA', hA'']
        abel
      rw [h0] at *
      rw [hsplit]
      rw [hsum0]
      abel

/-- **The cut is exact through `λ^L`, in series form.**  At a state of level
`0`, the terms of degree `≤ L` of the series `(A + λ B)^m` agree with those
computed from the compressed matrices `P A P`, `P B P`. -/
theorem sum_coefMat_trunc {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (lev : Fin n → ℕ)
    (hA : ∀ i j, A i j ≠ 0 → lev i = lev j)
    (hB : ∀ i j, B i j ≠ 0 → lev i ≤ lev j + 1 ∧ lev j ≤ lev i + 1) (L : ℕ)
    (m : ℕ) (x : ℝ) (i j : Fin n) (hi : lev i = 0) :
    (∑ k ∈ Finset.range (L + 1), x ^ k • coefMat A B m k) i j
      = (∑ k ∈ Finset.range (L + 1),
          x ^ k • coefMat (levProj lev L * A * levProj lev L)
            (levProj lev L * B * levProj lev L) m k) i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coefMat_trunc A B lev hA hB L m k i j (by omega)]

end YangMills

