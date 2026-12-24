import Mathlib

/-!
# YangMills.Flow

The flow rescaling map `m(λ) = 2 μ(λ) / √λ` of the gap profile, and the
existence and uniqueness of a halving point.

## Main results

* `halvingMap` — the gap profile of the flow, `m(λ) = 2 μ(λ) / √λ`;
* `exists_halving_point` — if `μ` is continuous on `(0, λ₀]`, positive at
  `λ₀`, and `μ(λ)/√λ → 0` as `λ → 0⁺`, then `m(λ) = 2μ(λ)/√λ` takes the value
  `m(λ₀)/2` somewhere in `(0, λ₀)`;
* `halving_point_unique` — uniqueness of the halving point under strict
  monotonicity of `m` on `(0, λ₀)`;
* `existsUnique_halving_point` — existence and uniqueness of the halving point.
-/

namespace YangMills

open scoped Topology

/-- The gap profile of the flow: `m(λ) = 2 μ(λ) / √λ`. -/
noncomputable def halvingMap (mu : ℝ → ℝ) (lam : ℝ) : ℝ := 2 * mu lam / Real.sqrt lam

/-- **Existence of the halving point.**  If `μ` is continuous on `(0, λ₀]`, positive at `λ₀`,
and `μ(λ)/√λ → 0` as `λ → 0⁺`, then `m(λ) = 2μ(λ)/√λ` takes the value `m(λ₀)/2` somewhere in `(0, λ₀)`. -/
theorem exists_halving_point (mu : ℝ → ℝ) (lam0 : ℝ) (hlam0 : 0 < lam0) (hmu0 : 0 < mu lam0)
    (hcont : ContinuousOn mu (Set.Ioc 0 lam0))
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ lam' ∈ Set.Ioo 0 lam0, halvingMap mu lam' = halvingMap mu lam0 / 2 := by
  set s : Set ℝ := Set.Ioo 0 lam0 with hsdef
  -- continuity of `halvingMap mu` on `Set.Ioc 0 lam0`
  have hcontF : ContinuousOn (halvingMap mu) (Set.Ioc 0 lam0) := by
    have h1 : ContinuousOn (fun x : ℝ => 2 * mu x / Real.sqrt x) (Set.Ioc 0 lam0) :=
      ContinuousOn.div (continuousOn_const.mul hcont) Real.continuous_sqrt.continuousOn
        (fun x hx => (Real.sqrt_ne_zero').2 hx.1)
    exact h1
  have hf : ContinuousOn (halvingMap mu) s := by
    rw [hsdef]
    exact hcontF.mono Set.Ioo_subset_Ioc_self
  -- left endpoint limit at `0`
  have hl_lim : Filter.Tendsto (halvingMap mu) (𝓝[s] 0) (𝓝 0) := by
    have h2 : Filter.Tendsto (halvingMap mu) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hlim.const_mul 2
      have h' : Filter.Tendsto (fun x : ℝ => 2 * mu x / Real.sqrt x)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [mul_div_assoc] using h
      exact h'
    rw [hsdef, nhdsWithin_Ioo_eq_nhdsGT hlam0]
    exact h2
  have : Filter.NeBot (𝓝[s] 0) := by
    rw [hsdef, nhdsWithin_Ioo_eq_nhdsGT hlam0]
    infer_instance
  -- right endpoint limit at `lam0`
  have hr_lim : Filter.Tendsto (halvingMap mu) (𝓝[s] lam0) (𝓝 (halvingMap mu lam0)) := by
    have h3 : ContinuousWithinAt (halvingMap mu) (Set.Ioc 0 lam0) lam0 :=
      hcontF.continuousWithinAt ⟨hlam0, le_rfl⟩
    have h4 : Filter.Tendsto (halvingMap mu) (𝓝[Set.Ioo 0 lam0] lam0)
        (𝓝 (halvingMap mu lam0)) :=
      h3.mono_left (nhdsWithin_mono lam0 Set.Ioo_subset_Ioc_self)
    rwa [hsdef]
  have : Filter.NeBot (𝓝[s] lam0) := by
    rw [hsdef]
    exact right_nhdsWithin_Ioo_neBot hlam0
  -- the target value lies strictly between the two endpoint values
  have hmem : halvingMap mu lam0 / 2 ∈ Set.Ioo (0 : ℝ) (halvingMap mu lam0) := by
    have hs0 : 0 < Real.sqrt lam0 := Real.sqrt_pos.2 hlam0
    have hpos : 0 < 2 * mu lam0 / Real.sqrt lam0 := div_pos (by linarith) hs0
    constructor
    · simp only [halvingMap]
      exact div_pos hpos (by norm_num)
    · simp only [halvingMap]
      linarith
  -- intermediate value on the preconnected set `s`
  have hIVT : Set.Ioo (0 : ℝ) (halvingMap mu lam0) ⊆ halvingMap mu '' s :=
    isPreconnected_Ioo.intermediate_value_Ioo
      (l₁ := 𝓝[s] 0) (l₂ := 𝓝[s] lam0) inf_le_right inf_le_right hf hl_lim hr_lim
  obtain ⟨lam', hlam's, hval⟩ := hIVT hmem
  refine ⟨lam', ?_, hval⟩
  rwa [hsdef] at hlam's

/-- **Uniqueness of the halving point** under strict monotonicity of `m` on `(0, λ₀)`. -/
theorem halving_point_unique (mu : ℝ → ℝ) (lam0 : ℝ) (hlam0 : 0 < lam0)
    (hmono : StrictMonoOn (halvingMap mu) (Set.Ioo 0 lam0))
    (lam1 lam2 : ℝ) (h1 : lam1 ∈ Set.Ioo 0 lam0) (h2 : lam2 ∈ Set.Ioo 0 lam0)
    (heq : halvingMap mu lam1 = halvingMap mu lam2) :
    lam1 = lam2 := by
  have _ : (0 : ℝ) < lam0 := hlam0
  exact hmono.injOn h1 h2 heq

/-- **Existence and uniqueness of the halving point.** -/
theorem existsUnique_halving_point (mu : ℝ → ℝ) (lam0 : ℝ) (hlam0 : 0 < lam0) (hmu0 : 0 < mu lam0)
    (hcont : ContinuousOn mu (Set.Ioc 0 lam0))
    (hlim : Filter.Tendsto (fun lam => mu lam / Real.sqrt lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hmono : StrictMonoOn (halvingMap mu) (Set.Ioo 0 lam0)) :
    ∃! lam' : ℝ, lam' ∈ Set.Ioo 0 lam0 ∧ halvingMap mu lam' = halvingMap mu lam0 / 2 := by
  obtain ⟨lam', hlam', heq⟩ := exists_halving_point mu lam0 hlam0 hmu0 hcont hlim
  refine ⟨lam', ⟨hlam', heq⟩, ?_⟩
  intro y ⟨hy, hyeq⟩
  exact halving_point_unique mu lam0 hlam0 hmono y lam' hy hlam' (hyeq.trans heq.symm)

end YangMills
