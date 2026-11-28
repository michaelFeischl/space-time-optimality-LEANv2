module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Smooth cutoffs of the positive identity with a common derivative
bound, used to approximate the actual triangular bubble in H¹. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBCellBubblePositiveCutInternal (s : ℝ) : ℝ := s*Real.smoothTransition (s-1)

private theorem positiveCut_smooth : ContDiff ℝ (⊤ : ℕ∞) planeNVBCellBubblePositiveCutInternal :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem positiveCut_zero {s : ℝ} (h : s≤1) : planeNVBCellBubblePositiveCutInternal s=0 := by
  rw [planeNVBCellBubblePositiveCutInternal,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

private theorem positiveCut_id {s : ℝ} (h : 2≤s) : planeNVBCellBubblePositiveCutInternal s=s := by
  rw [planeNVBCellBubblePositiveCutInternal,Real.smoothTransition.one_of_one_le (by linarith),mul_one]

private theorem positiveCut_derivative_bound : ∃ C : ℝ,1≤C ∧ ∀ x,‖deriv planeNVBCellBubblePositiveCutInternal x‖≤C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    (positiveCut_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro x
  by_cases hl : x<1
  · have he : planeNVBCellBubblePositiveCutInternal=ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
      (gt_mem_nhds hl).mono (fun _ hy => positiveCut_zero hy.le)
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact zero_le_one.trans (le_max_left ..)
  by_cases hr : 2<x
  · have he : planeNVBCellBubblePositiveCutInternal=ᶠ[𝓝 x] id := (lt_mem_nhds hr).mono (fun _ hy => positiveCut_id hy.le)
    rw [he.deriv_eq,deriv_id,norm_one]
    exact le_max_left .. 
  exact (hC x ⟨le_of_not_gt hl,le_of_not_gt hr⟩).trans (le_max_right ..)

noncomputable def planeNVBCellBubbleCutoffInternal (n : ℕ) (s : ℝ) : ℝ :=
  ((n:ℝ)+1)⁻¹*planeNVBCellBubblePositiveCutInternal (((n:ℝ)+1)*s)

theorem planeNVBCellBubbleCutoff_smooth_internal (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (planeNVBCellBubbleCutoffInternal n) :=
  contDiff_const.mul (positiveCut_smooth.comp (contDiff_const.mul contDiff_id))

theorem planeNVBCellBubbleCutoff_zero_internal (n : ℕ) (s : ℝ) (h : ((n:ℝ)+1)*s≤1) :
    planeNVBCellBubbleCutoffInternal n s=0 := by
  rw [planeNVBCellBubbleCutoffInternal,positiveCut_zero h,mul_zero]

theorem planeNVBCellBubbleCutoff_id_internal (n : ℕ) (s : ℝ) (h : 2≤((n:ℝ)+1)*s) :
    planeNVBCellBubbleCutoffInternal n s=s := by
  rw [planeNVBCellBubbleCutoffInternal,positiveCut_id h,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem planeNVBCellBubbleCutoff_bounds_internal (n : ℕ) (s : ℝ) (hs : 0≤s) :
    0≤planeNVBCellBubbleCutoffInternal n s ∧ planeNVBCellBubbleCutoffInternal n s≤s := by
  have he : planeNVBCellBubbleCutoffInternal n s=s*Real.smoothTransition (((n:ℝ)+1)*s-1) := by
    unfold planeNVBCellBubbleCutoffInternal planeNVBCellBubblePositiveCutInternal
    rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [he]
  exact ⟨mul_nonneg hs (Real.smoothTransition.nonneg _),(mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hs).trans_eq (mul_one _)⟩

theorem planeNVBCellBubbleCutoff_derivative_internal :
    ∃ C : ℝ,1≤C ∧ ∀ n x,‖deriv (planeNVBCellBubbleCutoffInternal n) x‖≤C := by
  obtain ⟨C,hC,h⟩ := positiveCut_derivative_bound
  refine ⟨C,hC,?_⟩
  intro n x
  let N : ℝ := (n:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have h₁ : HasDerivAt (fun z : ℝ => N*z) N x := by simpa using (hasDerivAt_id x).const_mul N
  have h₂ := (positiveCut_smooth.differentiable (by simp) (N*x)).hasDerivAt.comp x h₁
  have h₃ := h₂.const_mul N⁻¹
  have eqv : deriv (planeNVBCellBubbleCutoffInternal n) x=deriv planeNVBCellBubblePositiveCutInternal (N*x) := by
    change deriv (fun z : ℝ => N⁻¹*planeNVBCellBubblePositiveCutInternal (N*z)) x=_
    exact h₃.deriv.trans (by field_simp [hN.ne'])
  rw [eqv]
  exact h _

end SpaceTimeOptimality.Optimality
