import Mathlib
import YangMills.Basic
import YangMills.Animals

/-!
# YangMills.ToggleAlgebra

The toggle algebra of the dressing: on the excitation space `Exc σ = σ → Bool` the
operator `τ_γ` flips the plaquettes in the animal `γ`.  It creates the excitation
`γ` from the vacuum (a single matrix element), acts only on the coordinates of
`γ`, is an involution, and two animals with disjoint supports give commuting
operators.

## Main results

* `tau_vac`: `τ_γ` sends the vacuum to the excitation `γ`.
* `tau_vac_eq_iff`: the map `γ ↦ τ_γ vac` is injective.
* `toggleAt_eq_tau`: a single toggle is `τ_{s}`.
* `tau_comp`: `τ_γ τ_{γ'} = τ_{γ ∆ γ'}`.
* `tau_union_of_disjoint`: disjoint supports add.
* `tau_involutive`, `toggleAt_involutive`: each toggle is an involution.
* `tau_apply_of_notMem`: `τ_γ` acts only on the support.
* `excSupport_tau`: on supports, `τ_γ` is symmetric difference with `γ`.
* `tau_comm_of_disjoint`: disjoint supports commute.
* `tauLin_apply`, `tauLin_basis_vac`, `tauLin_comm_of_disjoint`, `tauLin_mul_self`:
  the linear form of the toggle algebra.
-/

namespace YangMills

open scoped symmDiff

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### The excitation space and the toggle -/

/-- The excitation space: a state records which plaquettes are excited. -/
abbrev Exc (σ : Type*) := σ → Bool

/-- The vacuum: nothing excited. -/
def vac : Exc σ := fun _ => false

/-- The support of a state: the excited plaquettes. -/
def excSupport (x : Exc σ) : Finset σ := Finset.univ.filter (fun s => x s = true)

/-- The toggle at one plaquette. -/
def toggleAt (s : σ) (x : Exc σ) : Exc σ := Function.update x s (! x s)

/-- The toggle operator of an animal: flips exactly the plaquettes of `γ`. -/
def tau (γ : Finset σ) (x : Exc σ) : Exc σ := fun s => xor (x s) (decide (s ∈ γ))

/-- the state with exactly the plaquettes of `γ` excited. -/
def ind (γ : Finset σ) : Exc σ := fun s => decide (s ∈ γ)

/-! ### Functional toggle algebra -/

omit [Fintype σ] in
theorem tau_vac (γ : Finset σ) : tau γ (vac : Exc σ) = ind γ := by
  funext s
  simp [tau, vac, ind]

omit [Fintype σ] in
theorem ind_injective : Function.Injective (ind : Finset σ → Exc σ) := by
  intro γ γ' h
  ext s
  have hs : decide (s ∈ γ) = decide (s ∈ γ') := congrFun h s
  simpa [ind] using hs

omit [Fintype σ] in
/-- **a single matrix element**: `τ_γ` maps the vacuum to the excitation `γ` and to nothing else. -/
theorem tau_vac_eq_iff (γ γ' : Finset σ) : tau γ (vac : Exc σ) = tau γ' (vac : Exc σ) ↔ γ = γ' := by
  rw [tau_vac, tau_vac]
  exact ⟨fun h => ind_injective h, fun h => h ▸ rfl⟩

omit [Fintype σ] in
theorem toggleAt_eq_tau (s : σ) : toggleAt s = tau ({s} : Finset σ) := by
  funext x t
  unfold toggleAt tau
  by_cases h : t = s
  · subst h
    simp [Function.update]
  · simp [Function.update, h]

omit [Fintype σ] in
private lemma decide_mem_symmDiff (γ γ' : Finset σ) (s : σ) :
    decide (s ∈ γ ∆ γ') = xor (decide (s ∈ γ)) (decide (s ∈ γ')) := by
  by_cases h1 : s ∈ γ <;> by_cases h2 : s ∈ γ' <;>
    simp [Finset.mem_symmDiff, h1, h2]

omit [Fintype σ] in
theorem tau_comp (γ γ' : Finset σ) (x : Exc σ) : tau γ (tau γ' x) = tau (γ ∆ γ') x := by
  funext s
  simp only [tau, decide_mem_symmDiff]
  rw [Bool.xor_assoc, Bool.xor_comm (decide (s ∈ γ')) (decide (s ∈ γ))]

omit [Fintype σ] in
theorem tau_union_of_disjoint {γ γ' : Finset σ} (h : Disjoint γ γ') (x : Exc σ) :
    tau γ (tau γ' x) = tau (γ ∪ γ') x := by
  rw [tau_comp, Finset.symmDiff_eq_union h]

omit [Fintype σ] in
theorem tau_involutive (γ : Finset σ) (x : Exc σ) : tau γ (tau γ x) = x := by
  rw [tau_comp]
  have h : γ ∆ γ = (∅ : Finset σ) := by
    ext s
    simp
  rw [h]
  funext s
  simp [tau]

omit [Fintype σ] in
/-- each single toggle is an involution -/
theorem toggleAt_involutive (s : σ) (x : Exc σ) : toggleAt s (toggleAt s x) = x := by
  rw [toggleAt_eq_tau, tau_involutive]

omit [Fintype σ] in
/-- **acts only on the support**: off `γ`, `τ_γ` leaves the state alone. -/
theorem tau_apply_of_notMem (γ : Finset σ) (x : Exc σ) {s : σ} (hs : s ∉ γ) :
    tau γ x s = x s := by
  simp [tau, hs]

/-- toggling changes the support exactly by the symmetric difference with `γ`. -/
theorem excSupport_tau (γ : Finset σ) (x : Exc σ) :
    excSupport (tau γ x) = excSupport x ∆ γ := by
  ext s
  simp only [excSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, tau]
  cases hxs : x s <;> by_cases hg : s ∈ γ <;> simp [hxs, hg]

omit [Fintype σ] in
/-- **commutation for disjoint supports**. -/
theorem tau_comm_of_disjoint {γ γ' : Finset σ} (h : Disjoint γ γ') :
    ∀ x : Exc σ, tau γ (tau γ' x) = tau γ' (tau γ x) := by
  intro x
  rw [tau_comp, tau_comp, Finset.symmDiff_eq_union h,
    Finset.symmDiff_eq_union (disjoint_comm.mp h), Finset.union_comm]

/-! ### Linear toggle algebra -/

/-- the linear operator on `Exc σ → ℝ` given by permuting the basis by `τ_γ`. -/
noncomputable def tauLin (γ : Finset σ) : (Exc σ → ℝ) →ₗ[ℝ] (Exc σ → ℝ) :=
  (Pi.basisFun ℝ (Exc σ)).constr ℝ (fun x => Pi.basisFun ℝ (Exc σ) (tau γ x))

private lemma tauLin_eq_funLeft (γ : Finset σ) :
    tauLin γ = LinearMap.funLeft ℝ ℝ (tau γ) := by
  apply (Pi.basisFun ℝ (Exc σ)).constr_eq
  intro y
  funext z
  simp only [LinearMap.funLeft_apply, Pi.basisFun_apply]
  by_cases h : z = tau γ y
  · have h2 : tau γ z = y := by
      rw [h]
      exact tau_involutive γ y
    rw [← h, h2]
    simp [Pi.single_eq_same]
  · have h2 : tau γ z ≠ y := by
      intro hh
      apply h
      have hh' := congrArg (tau γ) hh
      simpa [tau_involutive] using hh'
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h2]

theorem tauLin_apply (γ : Finset σ) (f : Exc σ → ℝ) :
    tauLin γ f = fun x => f (tau γ x) := by
  rw [tauLin_eq_funLeft]
  funext z
  rw [LinearMap.funLeft_apply]

/-- the vacuum vector and the excited basis vectors -/
theorem tauLin_basis_vac (γ : Finset σ) :
    tauLin γ (Pi.basisFun ℝ (Exc σ) (vac : Exc σ)) = Pi.basisFun ℝ (Exc σ) (ind γ) := by
  rw [tauLin_apply]
  funext z
  simp only [Pi.basisFun_apply]
  by_cases h : z = ind γ
  · have h2 : tau γ z = vac := by
      rw [h, ← tau_vac γ]
      exact tau_involutive γ vac
    rw [h2, h, Pi.single_eq_same, Pi.single_eq_same]
  · have h2 : tau γ z ≠ vac := by
      intro hh
      apply h
      have hh' := congrArg (tau γ) hh
      simpa [tau_involutive, tau_vac] using hh'
    rw [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h]

/-- **commutation for disjoint supports**, in linear form. -/
theorem tauLin_comm_of_disjoint {γ γ' : Finset σ} (h : Disjoint γ γ') :
    (tauLin γ).comp (tauLin γ') = (tauLin γ').comp (tauLin γ) := by
  ext f z
  simp only [LinearMap.comp_apply, tauLin_apply]
  rw [tau_comm_of_disjoint h z]

/-- `tauLin γ` is invertible, with inverse itself. -/
theorem tauLin_mul_self (γ : Finset σ) : (tauLin γ).comp (tauLin γ) = LinearMap.id := by
  ext f z
  simp only [LinearMap.comp_apply, tauLin_apply, LinearMap.id_apply]
  rw [tau_involutive]

end YangMills
