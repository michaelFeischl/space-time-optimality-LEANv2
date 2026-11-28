module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimOpenDomain
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The open one-dimensional spatial interval is bounded in its actual
Euclidean carrier. -/
theorem SpatialInterval.openDomain_isBounded (domain : SpatialInterval) :
    Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨|domain.left| + |domain.right|, ?_⟩
  intro x hx
  change domain.left < x 0 ∧ x 0 < domain.right at hx
  have hnorm : ‖x‖ = |x 0| := by
    have hxsingle : x = PiLp.single 2 (0 : Fin 1) (x 0) := by
      ext i
      fin_cases i
      simp
    rw [hxsingle, PiLp.norm_single]
    exact Real.norm_eq_abs _
  rw [hnorm]
  apply abs_le.mpr
  constructor
  · have hleft := neg_le_abs domain.left
    have hright_nonneg := abs_nonneg domain.right
    linarith
  · have hright := le_abs_self domain.right
    have hleft_nonneg := abs_nonneg domain.left
    linarith

end SpaceTimeOptimality.Optimality
