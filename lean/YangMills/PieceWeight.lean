import Mathlib
import YangMills.Spin
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp

/-!
# YangMills.PieceWeight

Weights on the graded piece `V_j ⊗ V_k`, nilpotence of the raising and
lowering operators on it, and the highest-weight-vector theorem: every nonzero
`e`-invariant subspace of the graded piece contains a nonzero vector killed by
`tensorE`.

## Main results

* `YangMills.tensorH_eigenvalue_of_mem_tensorPiece`: every eigenvalue of `tensorH`
  on the graded piece is the weight of some monomial basis element.
* `YangMills.tensorH_eigenvalue_le`: every eigenvalue on the piece is of the form
  `2 * m - (j + k)` with `m ≤ j + k`.
* `YangMills.tensorE_pow_eq_zero_of_mem_tensorPiece`,
  `YangMills.tensorF_pow_eq_zero_of_mem_tensorPiece`: `tensorE` and `tensorF` are
  nilpotent on the graded piece.
* `YangMills.exists_highest_weight_of_le`: every nonzero `e`-invariant subspace of
  the graded piece contains a nonzero highest-weight vector killed by `tensorE`.
-/

namespace YangMills

open scoped TensorProduct

variable {K : Type*} [Field K]

/-! ### Grading of the tensor square by the `X₀`-degree -/

/-- The subspace spanned by the monomial tensors whose `X₀`-degree is `d`. -/
private noncomputable def gradeW (j k : ℕ) (d : ℕ) :
    Submodule K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  Submodule.span K (Set.range fun p :
      {p : Fin (j + 1) × Fin (k + 1) // (p.1 : ℕ) + (p.2 : ℕ) = d} =>
    monoTensor K j k p.val.1 p.val.2)

/-- The subspace spanned by the monomial tensors whose `X₁`-degree is `d`. -/
private noncomputable def gradeWt (j k : ℕ) (d : ℕ) :
    Submodule K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :=
  Submodule.span K (Set.range fun p :
      {p : Fin (j + 1) × Fin (k + 1) // (j - (p.1 : ℕ)) + (k - (p.2 : ℕ)) = d} =>
    monoTensor K j k p.val.1 p.val.2)

private lemma monoTensor_mem_gradeW (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    monoTensor K j k a b ∈ gradeW (K := K) j k ((a : ℕ) + (b : ℕ)) := by
  apply Submodule.subset_span
  exact ⟨⟨(a, b), rfl⟩, rfl⟩

private lemma monoTensor_mem_gradeWt (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    monoTensor K j k a b ∈ gradeWt (K := K) j k
      ((j - (a : ℕ)) + (k - (b : ℕ))) := by
  apply Submodule.subset_span
  exact ⟨⟨(a, b), rfl⟩, rfl⟩

private lemma gradeW_eq_bot_of_gt (j k d : ℕ) (hd : j + k < d) :
    gradeW (K := K) j k d = ⊥ := by
  rw [gradeW]
  have hempty : (Set.range fun p :
      {p : Fin (j + 1) × Fin (k + 1) // (p.1 : ℕ) + (p.2 : ℕ) = d} =>
        monoTensor K j k p.val.1 p.val.2) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with ⟨p, -⟩
    have h1 : (p.val.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.val.1.2
    have h2 : (p.val.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.val.2.2
    have hp := p.property
    omega
  rw [hempty, Submodule.span_empty]

private lemma gradeWt_eq_bot_of_gt (j k d : ℕ) (hd : j + k < d) :
    gradeWt (K := K) j k d = ⊥ := by
  rw [gradeWt]
  have hempty : (Set.range fun p :
      {p : Fin (j + 1) × Fin (k + 1) // (j - (p.1 : ℕ)) + (k - (p.2 : ℕ)) = d} =>
        monoTensor K j k p.val.1 p.val.2) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with ⟨p, -⟩
    have h1 : (p.val.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.val.1.2
    have h2 : (p.val.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.val.2.2
    have hp := p.property
    omega
  rw [hempty, Submodule.span_empty]

/-! ### Eigenvalues of `tensorH` on the graded piece -/

/-- every eigenvalue of `tensorH` on the graded piece is one of the weights
`2(a+b) - (j+k)` of the monomial basis. -/
theorem tensorH_eigenvalue_of_mem_tensorPiece (j k : ℕ)
    {z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hz : z ∈ tensorPiece K j k) (hz0 : z ≠ 0) {mu : K} (heig : tensorH (K := K) z = mu • z) :
    ∃ p : Fin (j + 1) × Fin (k + 1),
      mu = ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K)) := by
  let B := tensorMonomialBasis K j k
  let x : tensorPiece K j k := ⟨z, hz⟩
  let c : Fin (j + 1) × Fin (k + 1) → K := fun p => B.repr x p
  let w : Fin (j + 1) × Fin (k + 1) → K :=
    fun p => ((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : K) - ((j + k : ℕ) : K))
  have hsum : ∑ p, c p • monoTensor K j k p.1 p.2 = z := by
    have h := congrArg (Submodule.subtype (tensorPiece K j k)) (B.sum_repr x)
    simp only [map_sum, map_smul, Submodule.coe_subtype] at h
    have hx : (x : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) = z := rfl
    rw [hx] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro p _
    rw [tensorMonomialBasis_apply]
  have hH : ∑ p, (c p * w p) • monoTensor K j k p.1 p.2 = mu • z := by
    have h := congrArg (tensorH (K := K)) hsum
    rw [map_sum, heig] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul, tensorH_monoTensor, smul_smul]
  have hmu : ∑ p, (mu * c p) • monoTensor K j k p.1 p.2 = mu • z := by
    rw [← hsum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [smul_smul]
  have hzero : ∑ p, (c p * (w p - mu)) • monoTensor K j k p.1 p.2 = 0 := by
    have h1 : ∑ p, (c p * w p) • monoTensor K j k p.1 p.2
        - ∑ p, (mu * c p) • monoTensor K j k p.1 p.2 = 0 :=
      sub_eq_zero.mpr (hH.trans hmu.symm)
    rw [← Finset.sum_sub_distrib] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro p _
    have hsub : c p * (w p - mu) = c p * w p - mu * c p := by ring
    rw [hsub]
    exact sub_smul (c p * w p) (mu * c p) (monoTensor K j k p.1 p.2)
  have hcoeff : ∀ p, c p * (w p - mu) = 0 :=
    (Fintype.linearIndependent_iff.mp (monoTensor_linearIndependent (K := K) j k))
      (fun p => c p * (w p - mu)) hzero
  have hex : ∃ p, c p ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hz0
    rw [← hsum]
    apply Finset.sum_eq_zero
    intro p _
    rw [hcon p, zero_smul]
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, ?_⟩
  rcases mul_eq_zero.mp (hcoeff p) with h | h
  · exact absurd h hp
  · exact (sub_eq_zero.mp h).symm

/-- every eigenvalue of `tensorH` on the piece is of the form `2 * m - (j + k)`
with `m ≤ j + k`. -/
theorem tensorH_eigenvalue_le (j k : ℕ) {z} (hz : z ∈ tensorPiece K j k) (hz0 : z ≠ 0)
    {mu : K} (heig : tensorH (K := K) z = mu • z) :
    ∃ m : ℕ, m ≤ j + k ∧ mu = ((2 * m : ℕ) : K) - ((j + k : ℕ) : K) := by
  obtain ⟨p, hp⟩ := tensorH_eigenvalue_of_mem_tensorPiece j k hz hz0 heig
  refine ⟨(p.1 : ℕ) + (p.2 : ℕ), ?_, ?_⟩
  · have h1 : (p.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.1.2
    have h2 : (p.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.2.2
    omega
  · rw [hp]
    congr 1
    push_cast
    ring

/-! ### Nilpotence of `tensorE` and `tensorF` on the graded piece -/

private lemma tensorE_monoTensor_mem_gradeW (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    tensorE (K := K) (monoTensor K j k a b) ∈
      gradeW (K := K) j k ((a : ℕ) + (b : ℕ) + 1) := by
  have ha : (a : ℕ) ≤ j := Nat.le_of_lt_succ a.2
  have hb : (b : ℕ) ≤ k := Nat.le_of_lt_succ b.2
  rw [monoTensor, tensorE_tmul, spinE_mono j a ha, spinE_mono k b hb]
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  apply Submodule.add_mem
  · by_cases hlt : (a : ℕ) + 1 ≤ j
    · refine Submodule.smul_mem _ _ ?_
      have hmem := monoTensor_mem_gradeW (K := K) j k
        (⟨(a : ℕ) + 1, by omega⟩ : Fin (j + 1)) b
      have hidx : ((⟨(a : ℕ) + 1, by omega⟩ : Fin (j + 1)) : ℕ) + (b : ℕ)
          = (a : ℕ) + (b : ℕ) + 1 := by
        have hval : ((⟨(a : ℕ) + 1, by omega⟩ : Fin (j + 1)) : ℕ) = (a : ℕ) + 1 := rfl
        rw [hval]; omega
      rw [hidx] at hmem
      simpa [monoTensor] using hmem
    · have haeq : (a : ℕ) = j := by omega
      have hc : (j : K) - (a : K) = 0 := by rw [haeq]; ring
      rw [hc, zero_smul]
      exact Submodule.zero_mem _
  · by_cases hlt : (b : ℕ) + 1 ≤ k
    · refine Submodule.smul_mem _ _ ?_
      have hmem := monoTensor_mem_gradeW (K := K) j k a
        (⟨(b : ℕ) + 1, by omega⟩ : Fin (k + 1))
      have hidx : (a : ℕ) + ((⟨(b : ℕ) + 1, by omega⟩ : Fin (k + 1)) : ℕ)
          = (a : ℕ) + (b : ℕ) + 1 := by
        have hval : ((⟨(b : ℕ) + 1, by omega⟩ : Fin (k + 1)) : ℕ) = (b : ℕ) + 1 := rfl
        rw [hval]; omega
      rw [hidx] at hmem
      simpa [monoTensor] using hmem
    · have hbeq : (b : ℕ) = k := by omega
      have hc : (k : K) - (b : K) = 0 := by rw [hbeq]; ring
      rw [hc, zero_smul]
      exact Submodule.zero_mem _

private lemma tensorE_mem_gradeW_succ (j k d : ℕ) {z}
    (hz : z ∈ gradeW (K := K) j k d) :
    tensorE (K := K) z ∈ gradeW (K := K) j k (d + 1) := by
  unfold gradeW at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    have hp : (p.val.1 : ℕ) + (p.val.2 : ℕ) = d := p.property
    have hmem := tensorE_monoTensor_mem_gradeW (K := K) j k p.val.1 p.val.2
    rw [hp] at hmem
    exact hmem
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

private lemma tensorE_pow_mem_gradeW (j k d N : ℕ) {z}
    (hz : z ∈ gradeW (K := K) j k d) :
    ((tensorE (K := K)) ^ N) z ∈ gradeW (K := K) j k (d + N) := by
  induction N generalizing z with
  | zero => simpa using hz
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h1 : ((tensorE (K := K)) ^ N) z ∈ gradeW (K := K) j k (d + N) := ih hz
    have h2 := tensorE_mem_gradeW_succ j k (d + N) h1
    rwa [show d + N + 1 = d + (N + 1) by omega] at h2

/-- `tensorE` is nilpotent on the graded piece: `e^(j+k+1) = 0` there. -/
theorem tensorE_pow_eq_zero_of_mem_tensorPiece (j k : ℕ)
    {z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hz : z ∈ tensorPiece K j k) :
    ((tensorE (K := K)) ^ (j + k + 1)) z = 0 := by
  unfold tensorPiece at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    have hmem := tensorE_pow_mem_gradeW (K := K) j k
      ((p.1 : ℕ) + (p.2 : ℕ)) (j + k + 1)
      (monoTensor_mem_gradeW (K := K) j k p.1 p.2)
    have h1 : (p.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.1.2
    have h2 : (p.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.2.2
    have hgt : j + k < (p.1 : ℕ) + (p.2 : ℕ) + (j + k + 1) := by omega
    rw [gradeW_eq_bot_of_gt j k _ hgt] at hmem
    simpa using hmem
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul c x _ ih => rw [map_smul, ih, smul_zero]

private lemma tensorF_monoTensor_mem_gradeWt (j k : ℕ) (a : Fin (j + 1)) (b : Fin (k + 1)) :
    tensorF (K := K) (monoTensor K j k a b) ∈
      gradeWt (K := K) j k ((j - (a : ℕ)) + (k - (b : ℕ)) + 1) := by
  have ha : (a : ℕ) ≤ j := Nat.le_of_lt_succ a.2
  have hb : (b : ℕ) ≤ k := Nat.le_of_lt_succ b.2
  rw [monoTensor, tensorF_tmul, spinF_mono j a ha, spinF_mono k b hb]
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  apply Submodule.add_mem
  · by_cases hpos : 1 ≤ (a : ℕ)
    · refine Submodule.smul_mem _ _ ?_
      have hmem := monoTensor_mem_gradeWt (K := K) j k
        (⟨(a : ℕ) - 1, by omega⟩ : Fin (j + 1)) b
      have hidx : (j - ((⟨(a : ℕ) - 1, by omega⟩ : Fin (j + 1)) : ℕ)) + (k - (b : ℕ))
          = (j - (a : ℕ)) + (k - (b : ℕ)) + 1 := by
        have hval : ((⟨(a : ℕ) - 1, by omega⟩ : Fin (j + 1)) : ℕ) = (a : ℕ) - 1 := rfl
        rw [hval]; omega
      rw [hidx] at hmem
      simpa [monoTensor] using hmem
    · have haeq : (a : ℕ) = 0 := by omega
      have hc : (a : K) = 0 := by rw [haeq]; simp
      rw [hc, zero_smul]
      exact Submodule.zero_mem _
  · by_cases hpos : 1 ≤ (b : ℕ)
    · refine Submodule.smul_mem _ _ ?_
      have hmem := monoTensor_mem_gradeWt (K := K) j k a
        (⟨(b : ℕ) - 1, by omega⟩ : Fin (k + 1))
      have hidx : (j - (a : ℕ)) + (k - ((⟨(b : ℕ) - 1, by omega⟩ : Fin (k + 1)) : ℕ))
          = (j - (a : ℕ)) + (k - (b : ℕ)) + 1 := by
        have hval : ((⟨(b : ℕ) - 1, by omega⟩ : Fin (k + 1)) : ℕ) = (b : ℕ) - 1 := rfl
        rw [hval]; omega
      rw [hidx] at hmem
      simpa [monoTensor] using hmem
    · have hbeq : (b : ℕ) = 0 := by omega
      have hc : (b : K) = 0 := by rw [hbeq]; simp
      rw [hc, zero_smul]
      exact Submodule.zero_mem _

private lemma tensorF_mem_gradeWt_succ (j k d : ℕ) {z}
    (hz : z ∈ gradeWt (K := K) j k d) :
    tensorF (K := K) z ∈ gradeWt (K := K) j k (d + 1) := by
  unfold gradeWt at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    have hp : (j - (p.val.1 : ℕ)) + (k - (p.val.2 : ℕ)) = d := p.property
    have hmem := tensorF_monoTensor_mem_gradeWt (K := K) j k p.val.1 p.val.2
    rw [hp] at hmem
    exact hmem
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

private lemma tensorF_pow_mem_gradeWt (j k d N : ℕ) {z}
    (hz : z ∈ gradeWt (K := K) j k d) :
    ((tensorF (K := K)) ^ N) z ∈ gradeWt (K := K) j k (d + N) := by
  induction N generalizing z with
  | zero => simpa using hz
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h1 : ((tensorF (K := K)) ^ N) z ∈ gradeWt (K := K) j k (d + N) := ih hz
    have h2 := tensorF_mem_gradeWt_succ j k (d + N) h1
    rwa [show d + N + 1 = d + (N + 1) by omega] at h2

/-- `tensorF` is nilpotent on the graded piece: `f^(j+k+1) = 0` there. -/
theorem tensorF_pow_eq_zero_of_mem_tensorPiece (j k : ℕ)
    {z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hz : z ∈ tensorPiece K j k) :
    ((tensorF (K := K)) ^ (j + k + 1)) z = 0 := by
  unfold tensorPiece at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    have hmem := tensorF_pow_mem_gradeWt (K := K) j k
      ((j - (p.1 : ℕ)) + (k - (p.2 : ℕ))) (j + k + 1)
      (monoTensor_mem_gradeWt (K := K) j k p.1 p.2)
    have h1 : (p.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.1.2
    have h2 : (p.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.2.2
    have hgt : j + k < (j - (p.1 : ℕ)) + (k - (p.2 : ℕ)) + (j + k + 1) := by omega
    rw [gradeWt_eq_bot_of_gt j k _ hgt] at hmem
    simpa using hmem
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul c x _ ih => rw [map_smul, ih, smul_zero]

/-! ### Highest-weight vectors in invariant subspaces -/

/-- **highest-weight vector in every nonzero invariant subspace**: an
`e`-invariant subspace of the graded piece contains a nonzero vector killed by
`tensorE`. -/
theorem exists_highest_weight_of_le (j k : ℕ)
    (U : Submodule K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)))
    (hU : U ≤ tensorPiece K j k) (hinv : ∀ z ∈ U, tensorE (K := K) z ∈ U) (hne : U ≠ ⊥) :
    ∃ z ∈ U, z ≠ 0 ∧ tensorE (K := K) z = 0 := by
  classical
  obtain ⟨z₀, hz₀U, hz₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hz₀P : z₀ ∈ tensorPiece K j k := hU hz₀U
  have hit : ∀ m : ℕ, ∀ x ∈ U, ((tensorE (K := K)) ^ m) x ∈ U := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      exact hinv _ (ih x hx)
  have hnil : ((tensorE (K := K)) ^ (j + k + 1)) z₀ = 0 :=
    tensorE_pow_eq_zero_of_mem_tensorPiece j k hz₀P
  let T : Finset ℕ := (Finset.range (j + k + 2)).filter
    (fun m => ((tensorE (K := K)) ^ m) z₀ ≠ 0)
  have h0 : 0 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa using hz₀ne⟩
  have hTne : T.Nonempty := ⟨0, h0⟩
  let m₀ := T.max' hTne
  have hm₀mem : m₀ ∈ T := Finset.max'_mem T hTne
  have hm₀prop : ((tensorE (K := K)) ^ m₀) z₀ ≠ 0 :=
    (Finset.mem_filter.mp hm₀mem).2
  have hm₀lt : m₀ < j + k + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hm₀mem).1
  have hm₀le : m₀ ≤ j + k := by
    have hne' : m₀ ≠ j + k + 1 := by
      intro h
      rw [h] at hm₀prop
      exact hm₀prop hnil
    omega
  refine ⟨((tensorE (K := K)) ^ m₀) z₀, hit m₀ z₀ hz₀U, hm₀prop, ?_⟩
  by_contra hcon
  have hmem : m₀ + 1 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [pow_succ', Module.End.mul_apply]
    exact hcon
  have hle : m₀ + 1 ≤ m₀ := Finset.le_max' T (m₀ + 1) hmem
  omega

/-! ### Stretch: sharper nilpotence and top-weight vectors -/

/-- the sharper nilpotence bound `tensorE^(2*(j+k)+1) = 0` (a weakening of the
core `j+k+1` bound). -/
theorem tensorE_pow_eq_zero_of_mem_tensorPiece' (j k : ℕ)
    {z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hz : z ∈ tensorPiece K j k) :
    ((tensorE (K := K)) ^ (2 * (j + k) + 1)) z = 0 := by
  rw [show 2 * (j + k) + 1 = (j + k) + (j + k + 1) by omega, pow_add,
    Module.End.mul_apply, tensorE_pow_eq_zero_of_mem_tensorPiece j k hz, map_zero]

/-- A right-associated product of the endomorphisms `φ - c • 1`. -/
private noncomputable def endProd {V : Type*} [AddCommGroup V] [Module K V]
    (φ : Module.End K V) : List K → Module.End K V
  | [] => 1
  | c :: rest => (φ - c • 1) * endProd φ rest

/-- On an eigenvector, the product `endProd φ L` acts by the product of the
scalar differences. -/
private lemma endProd_eigenvector {V : Type*} [AddCommGroup V] [Module K V]
    (φ : Module.End K V) (L : List K) (v : V) (w : K) (hv : φ v = w • v) :
    endProd φ L v = ((L.map (fun c => w - c)).prod) • v := by
  induction L with
  | nil => simp [endProd]
  | cons c rest ih =>
    rw [endProd, Module.End.mul_apply, ih, List.map_cons, List.prod_cons]
    have h1 : (φ - c • (1 : Module.End K V))
          (((rest.map (fun c => w - c)).prod) • v)
        = ((((rest.map (fun c => w - c)).prod) * w)
            - (c * ((rest.map (fun c => w - c)).prod))) • v := by
      rw [LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Module.End.one_apply, hv,
        smul_smul, smul_smul]
      exact (sub_smul ((rest.map (fun c => w - c)).prod * w)
        (c * (rest.map (fun c => w - c)).prod) v).symm
    rw [h1]
    congr 1
    ring

/-- If a list contains `w`, then the product of the differences `w - c` is `0`. -/
private lemma list_prod_map_sub_eq_zero (L : List K) {w : K} (hw : w ∈ L) :
    (L.map (fun c => w - c)).prod = 0 := by
  induction L with
  | nil => simp at hw
  | cons c rest ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; simp
    · rw [ih h, mul_zero]

/-- Split-operator eigenvector existence: if a product of `(φ - c • 1)` vanishes
and the space is nontrivial, then `φ` has an eigenvector with eigenvalue among
the scalars in the list. -/
private lemma exists_eigenvector_endProd {V : Type*} [AddCommGroup V] [Module K V]
    (φ : Module.End K V) (hV : Nontrivial V) :
    ∀ (L : List K), endProd φ L = 0 →
      ∃ c ∈ L, ∃ v : V, v ≠ 0 ∧ φ v = c • v := by
  intro L
  induction L with
  | nil =>
    intro h
    have h1 : (1 : Module.End K V) ≠ 0 := by
      intro h10
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hc := congrArg (fun f : Module.End K V => f v) h10
      simp only [Module.End.one_apply, LinearMap.zero_apply] at hc
      exact hv hc
    exact absurd h h1
  | cons c rest ih =>
    intro h
    by_cases hex : ∃ v : V, v ≠ 0 ∧ (φ - c • (1 : Module.End K V)) v = 0
    · obtain ⟨v, hvne, hv⟩ := hex
      refine ⟨c, by simp, v, hvne, ?_⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero] at hv
      exact hv
    · have hinj : Function.Injective (φ - c • (1 : Module.End K V)) := by
        intro x y hxy
        by_contra hne
        have hsub : (φ - c • (1 : Module.End K V)) (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        exact hex ⟨x - y, sub_ne_zero.mpr hne, hsub⟩
      have hrest : endProd φ rest = 0 := by
        ext v
        have hv : (φ - c • (1 : Module.End K V)) ((endProd φ rest) v) = 0 := by
          have h0 := congrArg (fun f : Module.End K V => f v) h
          have hun : endProd φ (c :: rest)
              = (φ - c • (1 : Module.End K V)) * endProd φ rest := rfl
          rw [hun, Module.End.mul_apply, LinearMap.zero_apply] at h0
          exact h0
        have hres : (endProd φ rest) v = 0 := hinj (by rw [hv, map_zero])
        simpa using hres
      obtain ⟨c', hc'mem, v, hvne, hvc⟩ := ih hrest
      exact ⟨c', by simp [hc'mem], v, hvne, hvc⟩

/-- The weight-list product `∏ (tensorH - w_d • 1)` vanishes on the graded piece. -/
private lemma endProd_tensorH_piece (j k : ℕ) {z}
    (hz : z ∈ tensorPiece K j k) :
    endProd (tensorH (K := K))
      ((List.range (j + k + 1)).map
        (fun d : ℕ => (((2 * d : ℕ) : K) - ((j + k : ℕ) : K)))) z = 0 := by
  set L : List K := (List.range (j + k + 1)).map
      (fun d : ℕ => (((2 * d : ℕ) : K) - ((j + k : ℕ) : K)))
  unfold tensorPiece at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    have h1 : (p.1 : ℕ) ≤ j := Nat.le_of_lt_succ p.1.2
    have h2 : (p.2 : ℕ) ≤ k := Nat.le_of_lt_succ p.2.2
    have hmem : (((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : K) - ((j + k : ℕ) : K)) ∈ L := by
      apply List.mem_map.mpr
      exact ⟨(p.1 : ℕ) + (p.2 : ℕ), List.mem_range.mpr (by omega), rfl⟩
    have hv : tensorH (K := K) (monoTensor K j k p.1 p.2)
        = (((2 * ((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : K) - ((j + k : ℕ) : K)) •
            monoTensor K j k p.1 p.2 := by
      rw [tensorH_monoTensor]
      congr 1
      push_cast
      ring
    rw [endProd_eigenvector (tensorH (K := K)) L (monoTensor K j k p.1 p.2) _ hv]
    rw [list_prod_map_sub_eq_zero L hmem, zero_smul]
  | zero => exact map_zero _
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul a x _ ih => rw [map_smul, ih, smul_zero]

private lemma tensorH_comm_tensorE_apply
    (z : TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    tensorH (K := K) (tensorE (K := K) z) - tensorE (K := K) (tensorH (K := K) z)
      = (2 : K) • tensorE (K := K) z := by
  have h := congrArg (fun f : Module.End K
      (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) => f z)
    (tensorH_comm_tensorE (K := K))
  rwa [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.mul_apply] at h

/-- a nonzero `e`-invariant subspace contains a nonzero `h`-eigenvector of the
top weight. -/
theorem exists_top_weight_of_le (j k : ℕ)
    (U : Submodule K (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)))
    (hU : U ≤ tensorPiece K j k) (hinvE : ∀ z ∈ U, tensorE (K := K) z ∈ U)
    (hinvF : ∀ z ∈ U, tensorF (K := K) z ∈ U) (hne : U ≠ ⊥) :
    ∃ z ∈ U, z ≠ 0 ∧ tensorE (K := K) z = 0 ∧
      ∃ m : ℕ, tensorH (K := K) z = (((2 * m : ℕ) : K) - ((j + k : ℕ) : K)) • z := by
  classical
  obtain ⟨z₀, hz₀U, hz₀ne, hz₀E⟩ := exists_highest_weight_of_le j k U hU hinvE hne
  obtain ⟨W, hWdef⟩ : ∃ W : Submodule K
      (TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)),
      W = U ⊓ LinearMap.ker (tensorE (K := K)) := ⟨_, rfl⟩
  have hWU : W ≤ U := by rw [hWdef]; exact inf_le_left
  have hWker : W ≤ LinearMap.ker (tensorE (K := K)) := by
    rw [hWdef]; exact inf_le_right
  have hz₀W : z₀ ∈ W := by
    rw [hWdef]
    exact ⟨hz₀U, by simpa [LinearMap.mem_ker] using hz₀E⟩
  have hWnt : Nontrivial W := by
    refine ⟨⟨(0 : W), ⟨z₀, hz₀W⟩, ?_⟩⟩
    intro h
    have hv := congrArg (Subtype.val : (↥W) →
      TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) h
    have hv' : z₀ = 0 := by simpa using hv.symm
    exact hz₀ne hv'
  have hHW : ∀ z ∈ W, tensorH (K := K) z ∈ W := by
    intro z hz
    rw [hWdef] at hz ⊢
    obtain ⟨hzU, hzK⟩ := hz
    have hzE : tensorE (K := K) z = 0 := by simpa [LinearMap.mem_ker] using hzK
    refine ⟨?_, ?_⟩
    · have hcomm := tensorE_comm_tensorF_apply (K := K) z
      rw [← hcomm]
      exact Submodule.sub_mem _ (hinvE _ (hinvF z hzU)) (hinvF _ (hinvE z hzU))
    · refine (LinearMap.mem_ker (f := tensorE (K := K))
        (y := tensorH (K := K) z)).mpr ?_
      have hc := tensorH_comm_tensorE_apply (K := K) z
      rw [hzE, map_zero, zero_sub, smul_zero] at hc
      exact neg_eq_zero.mp hc
  let ψ : Module.End K W := (tensorH (K := K)).restrict hHW
  set L : List K := (List.range (j + k + 1)).map
      (fun d : ℕ => (((2 * d : ℕ) : K) - ((j + k : ℕ) : K)))
  have hcoerce : ∀ (M : List K) (x : W),
      (((endProd (V := W) ψ M) x : W) :
          TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
        = (endProd (tensorH (K := K)) M) x.val := by
    intro M
    induction M with
    | nil => intro x; simp [endProd]
    | cons c rest ih =>
      intro x
      simp only [endProd, Module.End.mul_apply]
      rw [← ih x]
      rfl
  have hLzero : endProd (V := W) ψ L = 0 := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.zero_apply]
    apply Subtype.ext
    rw [Submodule.coe_zero, hcoerce L v]
    exact endProd_tensorH_piece j k (hU (hWU v.property))
  obtain ⟨c, hcL, v, hvne, hveig⟩ :=
    exists_eigenvector_endProd (V := W) ψ hWnt L hLzero
  have hc_mem : c ∈ L := hcL
  obtain ⟨d, hd_range, hd_eq⟩ := List.mem_map.mp hc_mem
  have hd_le : d ≤ j + k := by
    have := List.mem_range.mp hd_range
    omega
  refine ⟨v.val, ?_, ?_, ?_, d, ?_⟩
  · exact hWU v.property
  · intro hval
    exact hvne (Subtype.ext (by simpa using hval))
  · simpa [LinearMap.mem_ker] using hWker v.property
  · have hval := congrArg (Subtype.val : (↥W) →
        TensorProduct K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) hveig
    simp only [SetLike.val_smul] at hval
    rw [hd_eq, ← hval]
    rfl

end YangMills
