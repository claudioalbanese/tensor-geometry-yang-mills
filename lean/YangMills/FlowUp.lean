import Mathlib
import YangMills.Flow

/-!
# YangMills.FlowUp

The halving step at the upper (zero-gap) end: if `m(λ) = 2 μ(λ)/√λ → 0` as
`λ ↑ λ_c`, then the range of `m` on `(λ₀, λ_c)` contains `(0, m(λ₀)]`, so the
halving equation is solvable in `(λ₀, λ_c)` — the direction the flow of the
paper actually runs in.

## Main results

* `halvingMap_tendsto_zero_up` — `m(λ) → 0` as `λ → λ_c⁻`;
* `range_subset_up` — the range of `m` on `(λ₀, λ_c)` contains `(0, m(λ₀))`;
* `exists_halving_point_up` — the halving point in `(λ₀, λ_c)`;
* `halving_point_unique_up` — uniqueness of the halving point;
* `existsUnique_halving_point_up` — existence and uniqueness;
* `exists_halving_step_up` — the halving step from any `λ < λ_c`;
* `exists_halving_iterate_up` — its iteration.
-/

namespace YangMills

open scoped Topology

/-- the halving map tends to `0` at the zero-gap end. -/
theorem halvingMap_tendsto_zero_up (mu : ℝ → ℝ) (lamc : ℝ)
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam) (𝓝[<] lamc) (𝓝 0)) :
    Filter.Tendsto (halvingMap mu) (𝓝[<] lamc) (𝓝 0) := by
  have h := hlim.const_mul 2
  change Filter.Tendsto (fun x : ℝ => 2 * mu x / Real.sqrt x) (𝓝[<] lamc) (𝓝 0)
  simpa [mul_div_assoc] using h

/-- Continuity of the halving map on `[λ₀, λ_c]` when `λ₀ > 0`. -/
theorem continuousOn_halvingMap_Icc (mu : ℝ → ℝ) (lam0 lamc : ℝ) (h0 : 0 < lam0)
    (hcont : ContinuousOn mu (Set.Icc lam0 lamc)) :
    ContinuousOn (halvingMap mu) (Set.Icc lam0 lamc) := by
  change ContinuousOn (fun x : ℝ => 2 * mu x / Real.sqrt x) (Set.Icc lam0 lamc)
  exact ContinuousOn.div (continuousOn_const.mul hcont) Real.continuous_sqrt.continuousOn
    (fun x hx => Real.sqrt_ne_zero'.2 (lt_of_lt_of_le h0 hx.1))

/-- If `m → 0` at `λ_c⁻`, then for every `y > 0` there is `λ₁ ∈ (λ₀, λ_c)` with
`m(λ₁) < y`. -/
theorem exists_halvingMap_lt (mu : ℝ → ℝ) (lam0 lamc y : ℝ) (hlc : lam0 < lamc) (hy : 0 < y)
    (hlim : Filter.Tendsto (halvingMap mu) (𝓝[<] lamc) (𝓝 0)) :
    ∃ lam1 ∈ Set.Ioo lam0 lamc, halvingMap mu lam1 < y := by
  have h1 : ∀ᶠ x in 𝓝[<] lamc, halvingMap mu x ∈ Metric.ball (0 : ℝ) y :=
    hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) hy)
  have h2 : Set.Ioo lam0 lamc ∈ 𝓝[<] lamc := Ioo_mem_nhdsLT hlc
  have hev : ∀ᶠ x in 𝓝[<] lamc, x ∈ Set.Ioo lam0 lamc ∧ halvingMap mu x < y := by
    filter_upwards [h1, h2] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hd : dist (halvingMap mu x) 0 < y := by simpa [Metric.mem_ball] using hx
    rw [Real.dist_eq, sub_zero] at hd
    exact (abs_lt.mp hd).2
  exact hev.exists

/-- the range of `m` on `(λ₀, λ_c)` contains `(0, m(λ₀))`. -/
theorem range_subset_up (mu : ℝ → ℝ) (lam0 lamc : ℝ) (h0 : 0 < lam0) (hlc : lam0 < lamc)
    (hmu0 : 0 < mu lam0)
    (hcont : ContinuousOn mu (Set.Icc lam0 lamc))
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam) (𝓝[<] lamc) (𝓝 0)) :
    Set.Ioo (0 : ℝ) (halvingMap mu lam0) ⊆ halvingMap mu '' Set.Ioo lam0 lamc := by
  have _ := hmu0
  intro y hy
  obtain ⟨hy0, hylt⟩ := hy
  obtain ⟨lam1, hlam1, hlt⟩ :=
    exists_halvingMap_lt mu lam0 lamc y hlc hy0 (halvingMap_tendsto_zero_up mu lamc hlim)
  have hle : lam0 ≤ lam1 := le_of_lt hlam1.1
  have hcontIcc : ContinuousOn (halvingMap mu) (Set.Icc lam0 lam1) :=
    (continuousOn_halvingMap_Icc mu lam0 lamc h0 hcont).mono
      (Set.Icc_subset_Icc le_rfl (le_of_lt hlam1.2))
  have hmem : y ∈ Set.Icc (halvingMap mu lam1) (halvingMap mu lam0) :=
    ⟨le_of_lt hlt, le_of_lt hylt⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hle hcontIcc hmem
  refine ⟨c, ⟨?_, ?_⟩, hfc⟩
  · rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h] at hfc; linarith
    · exact h
  · exact lt_of_le_of_lt hc.2 hlam1.2

/-- **the halving point at the upper end.** -/
theorem exists_halving_point_up (mu : ℝ → ℝ) (lam0 lamc : ℝ) (h0 : 0 < lam0) (hlc : lam0 < lamc)
    (hmu0 : 0 < mu lam0)
    (hcont : ContinuousOn mu (Set.Icc lam0 lamc))
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam) (𝓝[<] lamc) (𝓝 0)) :
    ∃ lam' ∈ Set.Ioo lam0 lamc, halvingMap mu lam' = halvingMap mu lam0 / 2 := by
  have hpos : 0 < halvingMap mu lam0 := by
    unfold halvingMap
    exact div_pos (mul_pos (by norm_num) hmu0) (Real.sqrt_pos.2 h0)
  have hmem : halvingMap mu lam0 / 2 ∈ Set.Ioo (0 : ℝ) (halvingMap mu lam0) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, hfc⟩ := range_subset_up mu lam0 lamc h0 hlc hmu0 hcont hlim hmem
  exact ⟨c, hc, hfc⟩

theorem halving_point_unique_up (mu : ℝ → ℝ) (lam0 lamc : ℝ) (hlc : lam0 < lamc)
    (hinj : Set.InjOn (halvingMap mu) (Set.Ioo lam0 lamc))
    (lam1 lam2 : ℝ) (h1 : lam1 ∈ Set.Ioo lam0 lamc) (h2 : lam2 ∈ Set.Ioo lam0 lamc)
    (heq : halvingMap mu lam1 = halvingMap mu lam2) : lam1 = lam2 := by
  have _ := hlc
  exact hinj h1 h2 heq

theorem existsUnique_halving_point_up (mu : ℝ → ℝ) (lam0 lamc : ℝ) (h0 : 0 < lam0) (hlc : lam0 < lamc)
    (hmu0 : 0 < mu lam0)
    (hcont : ContinuousOn mu (Set.Icc lam0 lamc))
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam) (𝓝[<] lamc) (𝓝 0))
    (hinj : Set.InjOn (halvingMap mu) (Set.Ioo lam0 lamc)) :
    ∃! lam' : ℝ, lam' ∈ Set.Ioo lam0 lamc ∧ halvingMap mu lam' = halvingMap mu lam0 / 2 := by
  obtain ⟨lam', hlam', heq⟩ := exists_halving_point_up mu lam0 lamc h0 hlc hmu0 hcont hlim
  refine ⟨lam', ⟨hlam', heq⟩, ?_⟩
  intro y ⟨hy, hyeq⟩
  exact halving_point_unique_up mu lam0 lamc hlc hinj y lam' hy hlam' (hyeq.trans heq.symm)

/-- the halving step from any `λ < λ_c`: a solution in `(λ, λ_c)`. -/
theorem exists_halving_step_up (mu : ℝ → ℝ) (lam lamc : ℝ) (h0 : 0 < lam) (hlc : lam < lamc)
    (hmu : 0 < mu lam)
    (hcont : ContinuousOn mu (Set.Icc lam lamc))
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam) (𝓝[<] lamc) (𝓝 0)) :
    ∃ lam' ∈ Set.Ioo lam lamc, halvingMap mu lam' = halvingMap mu lam / 2 :=
  exists_halving_point_up mu lam lamc h0 hlc hmu hcont hlim

/-- Iterating the step keeps `λ_n` in `(λ₀, λ_c)` and halves `m` each time.

Note: the literal statement with `2 ^ n` is false at `n = 0` — the value
`m(λ₀)` is attained at the boundary `λ₀` and need not be attained again in
`(λ₀, λ_c)`.  We state the strictly-inside version with `2 ^ (n + 1)`. -/
theorem exists_halving_iterate_up (mu : ℝ → ℝ) (lam0 lamc : ℝ) (h0 : 0 < lam0) (hlc : lam0 < lamc)
    (hmu0 : 0 < mu lam0)
    (hcont : ContinuousOn mu (Set.Icc lam0 lamc))
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam) (𝓝[<] lamc) (𝓝 0)) (n : ℕ) :
    ∃ lamn ∈ Set.Ioo lam0 lamc, halvingMap mu lamn = halvingMap mu lam0 / 2 ^ (n + 1) := by
  have hpos : 0 < halvingMap mu lam0 := by
    unfold halvingMap
    exact div_pos (mul_pos (by norm_num) hmu0) (Real.sqrt_pos.2 h0)
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) < 2 := by norm_num
      _ = 2 * 1 := by ring
      _ ≤ 2 * 2 ^ n := by gcongr
      _ = 2 ^ (n + 1) := by ring
  have hmem : halvingMap mu lam0 / 2 ^ (n + 1) ∈ Set.Ioo (0 : ℝ) (halvingMap mu lam0) :=
    ⟨div_pos hpos (by positivity), div_lt_self hpos hgt⟩
  obtain ⟨c, hc, hfc⟩ := range_subset_up mu lam0 lamc h0 hlc hmu0 hcont hlim hmem
  exact ⟨c, hc, hfc⟩

end YangMills
