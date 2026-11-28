module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphClosedInternal
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The actual graph pairs of the compact-test distributional derivative
relation, with the inherited product `L²(V) × L²(V*)` metric. -/
abbrev HeatWeakTimeDerivativePairsInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :=
  {p : HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd //
    HasHeatWeakTimeDerivativeInternal n Ω tEnd p.1 p.2}

/-- Completeness of the `L²(0,T;V)` carrier. -/
noncomputable instance instCompleteSpaceHeatTimeL2VInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    CompleteSpace (HeatTimeL2V n Ω tEnd) := by
  unfold HeatTimeL2V
  infer_instance

/-- Completeness of the canonical `L²(0,T;V*)` carrier. -/
noncomputable instance instCompleteSpaceHeatTimeL2VDualInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    CompleteSpace (HeatTimeL2VDual n Ω tEnd) := by
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  unfold HeatTimeL2VDual
  infer_instance

/-- The exact distributional derivative graph is complete in the inherited
product `L²` metric, by its proved closedness. -/
noncomputable instance instCompleteSpaceHeatWeakTimeDerivativePairsInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    CompleteSpace (HeatWeakTimeDerivativePairsInternal n Ω tEnd) := by
  exact (isClosed_heatWeakTimeDerivativeInternal n Ω tEnd).completeSpace_coe

/-- The earlier value-domain graph carrier and the complete pair graph have
the same elements once the uniquely proved weak derivative is included. -/
noncomputable def heatWeakTimeGraphInternalEquivDerivativePairs
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    HeatWeakTimeGraphInternal n Ω tEnd ≃
      HeatWeakTimeDerivativePairsInternal n Ω tEnd where
  toFun u := ⟨(u.val, heatWeakTimeGraphDerivativeInternal n Ω tEnd u),
    (heatWeakTimeGraphInternal_hasDerivative_iff n Ω tEnd u _).2 rfl⟩
  invFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  left_inv := by
    intro u
    apply Subtype.ext
    rfl
  right_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((heatWeakTimeGraphInternal_hasDerivative_iff n Ω tEnd
        ⟨p.val.1, ⟨p.val.2, p.property⟩⟩ p.val.2).mp p.property).symm

end SpaceTimeOptimality.Optimality
