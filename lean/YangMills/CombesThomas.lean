import Mathlib

/-!
# YangMills.CombesThomas

A finite-dimensional form of the Combes--Thomas estimate.

On `Eu n = EuclideanSpace ℝ (Fin n)` a self-adjoint block operator
`H = diag d + V − E` with `V` entrywise nonnegative is conjugated by the
diagonal unitary `W = exp(α w)`.  If `w` is 1-Lipschitz on the support of
`V` and `(exp α − 1) ‖V‖ < m`, the conjugated resolvent obeys
`‖W R W⁻¹‖ ≤ 1/(m − (exp α − 1)‖V‖)`, where `‖R‖ ≤ 1/m`.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace YangMills

/-- The finite-dimensional Euclidean space `ℝⁿ`. -/
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

def matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Eu n →L[ℝ] Eu n :=
  LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 (fun i => ∑ j, A i j * x j)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      ext i
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      apply WithLp.ofLp_injective
      ext i
      simp [Finset.mul_sum, mul_left_comm] }

lemma matCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Eu n) (i : Fin n) :
    (matCLM A x) i = ∑ j, A i j * x j := rfl

lemma norm_sq_x {n : ℕ} (x : Eu n) : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_congr rfl (fun i _ => ?_)]
  rw [Real.norm_eq_abs, sq_abs]

def absVec {n : ℕ} (x : Eu n) : Eu n := WithLp.toLp 2 (fun i => |x i|)

lemma absVec_apply {n : ℕ} (x : Eu n) (i : Fin n) : (absVec x) i = |x i| := rfl

lemma norm_absVec {n : ℕ} (x : Eu n) : ‖absVec x‖ = ‖x‖ := by
  have hr : ‖absVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_x, norm_sq_x]
    simp [absVec_apply, sq_abs]
  nlinarith [norm_nonneg (absVec x), norm_nonneg x]


lemma norm_matCLM_le_of_abs_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, |A i j| ≤ B i j) :
    ‖matCLM A‖ ≤ ‖matCLM B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hsq : ‖matCLM A x‖ ^ 2 ≤ (‖matCLM B‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_x]
    have hterm : ∀ i : Fin n,
        ((matCLM A x) i) ^ 2 ≤ (∑ j, B i j * |x j|) ^ 2 := by
      intro i
      have h1 : |(matCLM A x) i| ≤ ∑ j, B i j * |x j| := by
        rw [matCLM_apply]
        calc |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| := by
              exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |A i j| * |x j| := by simp [abs_mul]
          _ ≤ ∑ j, B i j * |x j| := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
      have h2 : 0 ≤ ∑ j, B i j * |x j| :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hB i j) (abs_nonneg _))
      have habs : 0 ≤ |(matCLM A x) i| := abs_nonneg _
      have := sq_le_sq' (by linarith : -(∑ j, B i j * |x j|) ≤ |(matCLM A x) i|) h1
      calc ((matCLM A x) i) ^ 2 = |(matCLM A x) i| ^ 2 := by rw [sq_abs]
        _ ≤ (∑ j, B i j * |x j|) ^ 2 := this
    calc ∑ i, ((matCLM A x) i) ^ 2
        ≤ ∑ i, (∑ j, B i j * |x j|) ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = ‖matCLM B (absVec x)‖ ^ 2 := by
            rw [norm_sq_x]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [matCLM_apply]
            simp [absVec_apply]
      _ ≤ (‖matCLM B‖ * ‖absVec x‖) ^ 2 := by
            have := ContinuousLinearMap.le_opNorm (matCLM B) (absVec x)
            have h0 : 0 ≤ ‖matCLM B (absVec x)‖ := norm_nonneg _
            have h0' : 0 ≤ ‖matCLM B‖ * ‖absVec x‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            nlinarith [this, h0, h0']
      _ = (‖matCLM B‖ * ‖x‖) ^ 2 := by rw [norm_absVec]
  have hnn1 : 0 ≤ ‖matCLM A x‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖matCLM B‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [hsq, hnn1, hnn2]


def diagCLM {n : ℕ} (a : Fin n → ℝ) : Eu n →L[ℝ] Eu n := matCLM (Matrix.diagonal a)

lemma diagCLM_apply {n : ℕ} (a : Fin n → ℝ) (x : Eu n) (i : Fin n) :
    (diagCLM a x) i = a i * x i := by
  rw [diagCLM, matCLM_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma matCLM_single_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (matCLM A (EuclideanSpace.single j (1 : ℝ))) i = A i j := by
  rw [matCLM_apply]
  simp [PiLp.single_apply]


lemma diagCLM_single {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    diagCLM a (EuclideanSpace.single j (1 : ℝ))
      = a j • EuclideanSpace.single j (1 : ℝ) := by
  apply WithLp.ofLp_injective
  ext i
  rw [diagCLM_apply]
  simp [PiLp.single_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h]

lemma conj_entry {n : ℕ} (Hm : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (α : ℝ)
    (i j : Fin n) :
    ((diagCLM (fun k => Real.exp (α * w k)))
        ((matCLM Hm)
          ((diagCLM (fun k => Real.exp (-(α * w k))))
            (EuclideanSpace.single j (1 : ℝ))))) i
      = Real.exp (α * (w i - w j)) * Hm i j := by
  rw [diagCLM_single, map_smul, map_smul]
  rw [WithLp.ofLp_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [diagCLM_apply, matCLM_single_entry]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring


lemma sum_single_eq {n : ℕ} (x : Eu n) :
    ∑ j : Fin n, (x j) • EuclideanSpace.single j (1 : ℝ) = x := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x

lemma norm_le_of_entry_bound {n : ℕ} {T : Eu n →L[ℝ] Eu n}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, |(T (EuclideanSpace.single j (1 : ℝ))) i| ≤ B i j) :
    ‖T‖ ≤ ‖matCLM B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hx : x = ∑ j : Fin n, (x j) • EuclideanSpace.single j (1 : ℝ) :=
    (sum_single_eq x).symm
  have hT : T x = ∑ j : Fin n, (x j) • T (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    simp [map_smul]
  have hsq : ‖T x‖ ^ 2 ≤ (‖matCLM B‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_x]
    have hterm : ∀ i : Fin n,
        ((T x) i) ^ 2 ≤ (∑ j, B i j * |x j|) ^ 2 := by
      intro i
      have hcoord : (T x) i = ∑ j, (x j) * (T (EuclideanSpace.single j (1 : ℝ))) i := by
        rw [hT]
        simp [Finset.sum_apply, smul_eq_mul]
      have h1 : |(T x) i| ≤ ∑ j, B i j * |x j| := by
        rw [hcoord]
        calc |∑ j, x j * (T (EuclideanSpace.single j (1 : ℝ))) i|
            ≤ ∑ j, |x j * (T (EuclideanSpace.single j (1 : ℝ))) i| := by
              exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |x j| * |(T (EuclideanSpace.single j (1 : ℝ))) i| := by
              simp [abs_mul, mul_comm]
          _ ≤ ∑ j, B i j * |x j| := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
      have h2 : 0 ≤ ∑ j, B i j * |x j| :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hB i j) (abs_nonneg _))
      have habs : 0 ≤ |(T x) i| := abs_nonneg _
      have := sq_le_sq' (by linarith : -(∑ j, B i j * |x j|) ≤ |(T x) i|) h1
      calc ((T x) i) ^ 2 = |(T x) i| ^ 2 := by rw [sq_abs]
        _ ≤ (∑ j, B i j * |x j|) ^ 2 := this
    calc ∑ i, ((T x) i) ^ 2
        ≤ ∑ i, (∑ j, B i j * |x j|) ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = ‖matCLM B (absVec x)‖ ^ 2 := by
            rw [norm_sq_x]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [matCLM_apply]
            simp [absVec_apply]
      _ ≤ (‖matCLM B‖ * ‖absVec x‖) ^ 2 := by
            have := ContinuousLinearMap.le_opNorm (matCLM B) (absVec x)
            have h0 : 0 ≤ ‖matCLM B (absVec x)‖ := norm_nonneg _
            have h0' : 0 ≤ ‖matCLM B‖ * ‖absVec x‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            nlinarith [this, h0, h0']
      _ = (‖matCLM B‖ * ‖x‖) ^ 2 := by rw [norm_absVec]
  have hnn1 : 0 ≤ ‖T x‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖matCLM B‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [hsq, hnn1, hnn2]


set_option synthInstance.maxHeartbeats 400000 in
lemma resolvent_perturb {n : ℕ} {m : ℝ} (hm : 0 < m)
    {A R δ : Eu n →L[ℝ] Eu n}
    (hRA : R * A = 1) (hAR : A * R = 1) (hR : ‖R‖ ≤ 1 / m) (hδ : ‖δ‖ < m) :
    ∃ R' : Eu n →L[ℝ] Eu n,
      R' * (A + δ) = 1 ∧ (A + δ) * R' = 1 ∧ ‖R'‖ ≤ 1 / (m - ‖δ‖) := by
  classical
  set S : Eu n →L[ℝ] Eu n := -(R * δ)
  have hSle : ‖S‖ ≤ ‖R‖ * ‖δ‖ := by
    rw [show S = -(R * δ) from rfl, norm_neg]
    exact norm_mul_le _ _
  have hSle' : ‖S‖ ≤ (1 / m) * ‖δ‖ :=
    hSle.trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hS : ‖S‖ < 1 := by
    have hpos : 0 < 1 / m := one_div_pos.mpr hm
    have : (1 / m) * ‖δ‖ < (1 / m) * m := mul_lt_mul_of_pos_left hδ hpos
    have hmul : (1 / m) * m = 1 := by field_simp
    nlinarith [hSle', this, hm, norm_nonneg δ]
  let G : Eu n →L[ℝ] Eu n := ∑' k : ℕ, S ^ k
  have hGright : G * (1 - S) = 1 := geom_series_mul_neg S hS
  have hGleft : (1 - S) * G = 1 := mul_neg_geom_series S hS
  have hAS : A * (1 - S) = A + δ := by
    have hARδ : A * (R * δ) = δ := by rw [← mul_assoc, hAR, one_mul]
    have hmneg : A * (-(R * δ)) = -(A * (R * δ)) := mul_neg A (R * δ)
    calc A * (1 - S) = A - A * S := by rw [mul_sub, mul_one]
      _ = A - A * (-(R * δ)) := by rw [show S = -(R * δ) from rfl]
      _ = A - (-(A * (R * δ))) := by rw [hmneg]
      _ = A + A * (R * δ) := by abel
      _ = A + δ := by rw [hARδ]
  have hRS : R * (A + δ) = 1 - S := by
    have : S = -(R * δ) := rfl
    rw [this, mul_add, hRA]
    simp [sub_neg_eq_add]
  refine ⟨G * R, ?_, ?_, ?_⟩
  · calc (G * R) * (A + δ) = G * (R * (A + δ)) := by rw [mul_assoc]
      _ = G * (1 - S) := by rw [hRS]
      _ = 1 := hGright
  · calc (A + δ) * (G * R) = A * (1 - S) * (G * R) := by rw [hAS]
      _ = A * ((1 - S) * G) * R := by simp only [mul_assoc]
      _ = A * 1 * R := by rw [hGleft]
      _ = 1 := by rw [mul_one, hAR]
  · have hGnorm : ‖G‖ ≤ (1 - ‖S‖)⁻¹ := by
      have ht := tsum_geometric_le_of_norm_lt_one S hS
      have h1 : ‖(1 : Eu n →L[ℝ] Eu n)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro x
        simp
      have hGnonneg : 0 ≤ (1 - ‖S‖)⁻¹ := inv_nonneg.mpr (by linarith [hS])
      linarith
    have hden : 0 < 1 - ‖S‖ := by linarith [hS]
    have hden2 : 0 < m - ‖δ‖ := by linarith
    have hGnorm' : ‖G‖ ≤ m / (m - ‖δ‖) := by
      have h1 : (1 - ‖S‖)⁻¹ ≤ (1 - (1/m) * ‖δ‖)⁻¹ := by
        apply inv_anti₀
        · have hmul : (1 / m) * m = 1 := by field_simp
          have hlt : (1 / m) * ‖δ‖ < (1 / m) * m :=
            mul_lt_mul_of_pos_left hδ (one_div_pos.mpr hm)
          linarith
        · linarith [hSle']
      have h2 : (1 - (1/m) * ‖δ‖)⁻¹ = m / (m - ‖δ‖) := by
        field_simp
      linarith
    calc ‖G * R‖ ≤ ‖G‖ * ‖R‖ := norm_mul_le _ _
      _ ≤ (m / (m - ‖δ‖)) * (1 / m) := by
          apply mul_le_mul hGnorm' hR (norm_nonneg _) (by positivity)
      _ = 1 / (m - ‖δ‖) := by field_simp


lemma diagCLM_mul {n : ℕ} (a b : Fin n → ℝ) :
    diagCLM a * diagCLM b = diagCLM (fun i => a i * b i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  ext i
  simp [diagCLM_apply, mul_assoc]

lemma diagCLM_one {n : ℕ} : diagCLM (fun _ : Fin n => (1 : ℝ)) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  ext i
  simp [diagCLM_apply]

lemma diagExp_mul_inv {n : ℕ} (w : Fin n → ℝ) (α : ℝ) :
    diagCLM (fun i => Real.exp (α * w i)) *
      diagCLM (fun i => Real.exp (-(α * w i))) = 1 := by
  rw [diagCLM_mul]
  have hfun : (fun i => Real.exp (α * w i) * Real.exp (-(α * w i)))
      = fun _ : Fin n => (1 : ℝ) := by
    funext i
    rw [← Real.exp_add]
    ring_nf
    simp
  rw [hfun, diagCLM_one]


lemma delta_entry {n : ℕ} (d w : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (E α : ℝ) (i j : Fin n) :
    (((diagCLM (fun k => Real.exp (α * w k)) *
        (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n)) *
        diagCLM (fun k => Real.exp (-(α * w k)))) -
        (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n)))
      (EuclideanSpace.single j (1 : ℝ))) i
      = (Real.exp (α * (w i - w j)) - 1) * (Matrix.diagonal d + V) i j := by
  set H : Eu n →L[ℝ] Eu n := matCLM (Matrix.diagonal d + V)
  set A : Eu n →L[ℝ] Eu n := H - E • (1 : Eu n →L[ℝ] Eu n)
  set W : Eu n →L[ℝ] Eu n := diagCLM (fun k => Real.exp (α * w k))
  set Wi : Eu n →L[ℝ] Eu n := diagCLM (fun k => Real.exp (-(α * w k)))
  have hWi : Wi (EuclideanSpace.single j (1 : ℝ))
      = Real.exp (-(α * w j)) • EuclideanSpace.single j (1 : ℝ) := by
    rw [show Wi = diagCLM (fun k => Real.exp (-(α * w k))) from rfl]
    exact diagCLM_single _ j
  have hHsing : (H (EuclideanSpace.single j (1 : ℝ))) i
      = (Matrix.diagonal d + V) i j := by
    rw [show H = matCLM (Matrix.diagonal d + V) from rfl]
    exact matCLM_single_entry _ i j
  have hWsmul : ∀ x : Eu n, W x i = Real.exp (α * w i) * x i := by
    intro x
    rw [show W = diagCLM (fun k => Real.exp (α * w k)) from rfl]
    exact diagCLM_apply _ x i
  have hA : (A (EuclideanSpace.single j (1 : ℝ))) i
      = (Matrix.diagonal d + V) i j - E * (EuclideanSpace.single j (1 : ℝ)) i := by
    rw [show A = H - E • (1 : Eu n →L[ℝ] Eu n) from rfl]
    rw [ContinuousLinearMap.sub_apply]
    rw [WithLp.ofLp_sub]
    rw [Pi.sub_apply, hHsing]
    simp [Pi.smul_apply, smul_eq_mul]
  have hconj_apply : (W * A * Wi) (EuclideanSpace.single j (1 : ℝ))
      = Real.exp (-(α * w j)) • (W (A (EuclideanSpace.single j (1 : ℝ)))) := by
    simp only [ContinuousLinearMap.mul_apply]
    rw [hWi, map_smul, map_smul]
  have hconj : ((W * A * Wi) (EuclideanSpace.single j (1 : ℝ))) i
      = Real.exp (α * w i) * (Real.exp (-(α * w j)) *
          ((Matrix.diagonal d + V) i j - E * (EuclideanSpace.single j (1 : ℝ)) i)) := by
    rw [hconj_apply]
    rw [WithLp.ofLp_smul]
    rw [Pi.smul_apply, smul_eq_mul]
    rw [hWsmul, hA]
    ring
  change ((W * A * Wi) (EuclideanSpace.single j (1 : ℝ)) - A (EuclideanSpace.single j (1 : ℝ))) i = _
  rw [WithLp.ofLp_sub, Pi.sub_apply, hconj, hA]
  by_cases hij : i = j
  · subst hij
    have hexp : Real.exp (α * w i) * Real.exp (-(α * w i)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    rw [← mul_assoc, hexp, one_mul, sub_self]
    simp
  · have hsingle : (EuclideanSpace.single j (1 : ℝ)) i = 0 := by
      simp [PiLp.single_apply, hij]
    rw [hsingle]
    rw [mul_zero, sub_zero]
    rw [← mul_assoc, ← Real.exp_add]
    have : α * w i + -(α * w j) = α * (w i - w j) := by ring
    rw [this]
    ring


lemma abs_exp_sub_one_le {α x : ℝ} (hα : 0 ≤ α) (hx : |x| ≤ 1) :
    |Real.exp (α * x) - 1| ≤ Real.exp α - 1 := by
  have hxle : Real.exp (α * x) ≤ Real.exp α := by
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp hx).2
    nlinarith
  have hxge : Real.exp (-α) ≤ Real.exp (α * x) := by
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp hx).1
    nlinarith
  have hα1 : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hpos : 0 < Real.exp α := lt_of_lt_of_le zero_lt_one hα1
  have h2 : 2 - Real.exp α ≤ Real.exp (-α) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ hpos]
    nlinarith [sq_nonneg (Real.exp α - 1), hpos]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith
  · linarith

lemma matCLM_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (c • A) = c • matCLM A := by
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  ext i
  simp [matCLM_apply, Finset.mul_sum, mul_assoc]

lemma delta_norm_bound {n : ℕ} (d w : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hV : ∀ i j, 0 ≤ V i j)
    (hw : ∀ i j, V i j ≠ 0 → |w i - w j| ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (E : ℝ) :
    ‖(diagCLM (fun k => Real.exp (α * w k)) *
        (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n)) *
        diagCLM (fun k => Real.exp (-(α * w k)))) -
      (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n))‖
      ≤ (Real.exp α - 1) * ‖matCLM V‖ := by
  have hC : 0 ≤ Real.exp α - 1 := by
    have := Real.one_le_exp hα
    linarith
  have hentry : ∀ i j : Fin n,
      |(((diagCLM (fun k => Real.exp (α * w k)) *
          (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n)) *
          diagCLM (fun k => Real.exp (-(α * w k)))) -
          (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n)))
        (EuclideanSpace.single j (1 : ℝ))) i|
      ≤ ((Real.exp α - 1) • V) i j := by
    intro i j
    rw [delta_entry d w V E α i j]
    by_cases hij : i = j
    · subst hij
      have hdiag : (Matrix.diagonal d + V) i i = d i + V i i := by
        simp
      rw [hdiag]
      have hzero : Real.exp (α * (w i - w i)) - 1 = 0 := by
        rw [sub_self, mul_zero, Real.exp_zero, sub_self]
      rw [hzero, zero_mul, abs_zero]
      simp [mul_nonneg hC (hV i i)]
    · have hoff : (Matrix.diagonal d + V) i j = V i j := by
        simp [Matrix.diagonal_apply_ne _ hij]
      rw [hoff]
      by_cases hVij : V i j = 0
      · rw [hVij, mul_zero, abs_zero]
        simp [hVij]
      · have hlip := hw i j hVij
        have h1 := abs_exp_sub_one_le hα hlip
        rw [abs_mul, abs_of_nonneg (hV i j)]
        have hmul : |Real.exp (α * (w i - w j)) - 1| * V i j
            ≤ (Real.exp α - 1) * V i j :=
          mul_le_mul_of_nonneg_right h1 (hV i j)
        simpa using hmul
  have hbound := norm_le_of_entry_bound (T := _) (B := (Real.exp α - 1) • V)
    (fun i j => by simp [mul_nonneg hC (hV i j)]) hentry
  have hms : matCLM ((Real.exp α - 1) • V) = (Real.exp α - 1) • matCLM V :=
    matCLM_smul _ V
  rw [hms] at hbound
  rw [norm_smul, Real.norm_of_nonneg hC] at hbound
  exact hbound


lemma diagExp_inv_mul {n : ℕ} (w : Fin n → ℝ) (α : ℝ) :
    diagCLM (fun i => Real.exp (-(α * w i))) *
      diagCLM (fun i => Real.exp (α * w i)) = 1 := by
  rw [diagCLM_mul]
  have hfun : (fun i => Real.exp (-(α * w i)) * Real.exp (α * w i))
      = fun _ : Fin n => (1 : ℝ) := by
    funext i
    rw [← Real.exp_add]
    ring_nf
    simp
  rw [hfun, diagCLM_one]

set_option synthInstance.maxHeartbeats 400000 in
theorem combes_thomas {n : ℕ} {d w : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : ∀ i j, 0 ≤ V i j)
    (hw : ∀ i j, V i j ≠ 0 → |w i - w j| ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) {E m : ℝ} (hm : 0 < m)
    {R : Eu n →L[ℝ] Eu n}
    (hRA : R * (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n)) = 1)
    (hAR : (matCLM (Matrix.diagonal d + V) - E • (1 : Eu n →L[ℝ] Eu n)) * R = 1)
    (hR : ‖R‖ ≤ 1 / m)
    (hη : (Real.exp α - 1) * ‖matCLM V‖ < m) :
    ‖diagCLM (fun i => Real.exp (α * w i)) * R *
        diagCLM (fun i => Real.exp (-(α * w i)))‖
      ≤ 1 / (m - (Real.exp α - 1) * ‖matCLM V‖) := by
  let H : Eu n →L[ℝ] Eu n := matCLM (Matrix.diagonal d + V)
  let A : Eu n →L[ℝ] Eu n := H - E • (1 : Eu n →L[ℝ] Eu n)
  let W : Eu n →L[ℝ] Eu n := diagCLM (fun k => Real.exp (α * w k))
  let Wi : Eu n →L[ℝ] Eu n := diagCLM (fun k => Real.exp (-(α * w k)))
  have hRAs : R * A = 1 := by simpa [A, H] using hRA
  have hARs : A * R = 1 := by simpa [A, H] using hAR
  have hWWi : W * Wi = 1 := by simpa [W, Wi] using diagExp_mul_inv w α
  have hWiW : Wi * W = 1 := by simpa [W, Wi] using diagExp_inv_mul w α
  let δ : Eu n →L[ℝ] Eu n := W * A * Wi - A
  have hδnorm : ‖δ‖ ≤ (Real.exp α - 1) * ‖matCLM V‖ := by
    simpa [δ, A, H, W, Wi] using delta_norm_bound d w V hV hw α hα E
  have hδlt : ‖δ‖ < m := by linarith
  obtain ⟨R', hR'1, hR'2, hR'norm⟩ :=
    resolvent_perturb hm hRAs hARs hR hδlt
  have hAδ : A + δ = W * A * Wi := by
    simp only [δ]
    abel
  have hleft : (W * R * Wi) * (A + δ) = 1 := by
    rw [hAδ]
    calc (W * R * Wi) * (W * A * Wi)
        = W * R * (Wi * W) * A * Wi := by simp only [mul_assoc]
      _ = W * R * A * Wi := by rw [hWiW, mul_one]
      _ = W * (R * A) * Wi := by rw [mul_assoc W R A]
      _ = W * Wi := by rw [hRAs, mul_one]
      _ = 1 := hWWi
  have hright : (A + δ) * (W * R * Wi) = 1 := by
    rw [hAδ]
    calc (W * A * Wi) * (W * R * Wi)
        = W * A * (Wi * W) * R * Wi := by simp only [mul_assoc]
      _ = W * A * R * Wi := by rw [hWiW, mul_one]
      _ = W * (A * R) * Wi := by rw [mul_assoc W A R]
      _ = W * Wi := by rw [hARs, mul_one]
      _ = 1 := hWWi
  have heq : W * R * Wi = R' := by
    calc W * R * Wi = (W * R * Wi) * 1 := by rw [mul_one]
      _ = (W * R * Wi) * ((A + δ) * R') := by rw [hR'2, mul_one]
      _ = ((W * R * Wi) * (A + δ)) * R' := by simp only [mul_assoc]
      _ = R' := by rw [hleft, one_mul]
  have hC : 0 ≤ Real.exp α - 1 := by
    have := Real.one_le_exp hα
    linarith
  have hpos : 0 < m - (Real.exp α - 1) * ‖matCLM V‖ := by linarith
  have hle : m - (Real.exp α - 1) * ‖matCLM V‖ ≤ m - ‖δ‖ := by linarith
  calc ‖W * R * Wi‖ = ‖R'‖ := by rw [heq]
    _ ≤ 1 / (m - ‖δ‖) := hR'norm
    _ ≤ 1 / (m - (Real.exp α - 1) * ‖matCLM V‖) :=
        one_div_le_one_div_of_le hpos hle

end YangMills