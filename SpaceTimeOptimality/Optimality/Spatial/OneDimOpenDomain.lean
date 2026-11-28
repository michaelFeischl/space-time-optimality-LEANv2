module

public import SpaceTimeOptimality.Optimality.Spatial.SpatialInterval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Basic

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The open one-dimensional PDE domain inside a positive spatial interval. -/
@[expose] noncomputable def SpatialInterval.openDomain
    (I : SpatialInterval) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | I.left < x 0 ∧ x 0 < I.right},
    isOpen_Ioo.preimage (PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin 1 => ℝ) 0)⟩

end SpaceTimeOptimality.Optimality
