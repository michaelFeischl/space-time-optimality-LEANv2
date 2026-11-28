module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotCLM
public import SpaceTimeOptimality.Optimality.Semantics.TimePartition
public import Mathlib.Analysis.Distribution.TestFunction

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The model load has an L² spatial-dual weak time derivative separately on
each slab of the given initial partition. -/
@[expose] def HeatModelLoadHasInitialH1
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {t : ℝ // 0 < t}) (P₀ : TimePartition tEnd)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val))) : Prop :=
  ∀ j : Fin P₀.slabCount,
    let a := P₀.cut j.castSucc
    let b := P₀.cut j.succ
    ∃ g : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo a b)),
      ∀ φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
        (∫ t : ℝ, deriv φ t • spatialGelfandPivotCLMInternal n Ω (f t)
          ∂(volume.restrict (Ioo a b))) =
        -(∫ t : ℝ, φ t • g t ∂(volume.restrict (Ioo a b)))

end SpaceTimeOptimality.Optimality
