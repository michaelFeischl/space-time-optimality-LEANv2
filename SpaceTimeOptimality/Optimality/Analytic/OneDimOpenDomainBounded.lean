module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimOpenDomain
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.MetricSpace.Bounded

public section

namespace SpaceTimeOptimality.Optimality

/-- The one-dimensional open PDE domain is bounded by its defining endpoints. -/
theorem SpatialInterval.openDomain_isBounded (I : SpatialInterval) :
    Bornology.IsBounded (I.openDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hbox : Bornology.IsBounded
      (Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo I.left I.right)) :=
    Bornology.IsBounded.pi (fun _ => Metric.isBounded_Ioo I.left I.right)
  rw [Bornology.isBounded_induced]
  apply hbox.subset
  rintro y ⟨x, hx, rfl⟩ i hi
  change I.left < x 0 ∧ x 0 < I.right at hx
  fin_cases i
  exact hx

end SpaceTimeOptimality.Optimality
