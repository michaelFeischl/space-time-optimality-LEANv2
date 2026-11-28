module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! FTC relation between a continuous representative and a Bochner L² derivative
on a physical slab with complete target space. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- On a complete target, the given L² class satisfies the closed-slab FTC
identity for a continuous representative of `v`. On an actual positive slab,
the weak-derivative equivalence identifies this relation with H¹ regularity. -/
def HasSlabLoadDerivativeInternal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : ℝ → E) (a b : ℝ) (g : Lp E 2 (volume.restrict (Ioo a b))) : Prop :=
  ∃ F : ℝ → E, ContinuousOn F (Icc a b) ∧ F =ᵐ[volume.restrict (Ioo a b)] v ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ x in s..t, (g x : E)

end SpaceTimeOptimality.Optimality
