module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangle
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Convex.Segment

/-! The geometric domain conditions on a polygon in the physical plane. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- A bounded connected open polygonal domain with a Lipschitz boundary. -/
def PolygonalLipschitzDomain (Ω : Set NVBPlane) : Prop :=
  IsOpen Ω ∧
  Bornology.IsBounded Ω ∧
  IsConnected Ω ∧
  (∃ E : Finset (NVBPlane × NVBPlane),
    frontier Ω =
      ⋃ q ∈ (E : Set (NVBPlane × NVBPlane)), segment ℝ q.1 q.2) ∧
  (∀ p ∈ frontier Ω,
    ∃ (r : ℝ) (e : NVBPlane ≃ₗᵢ[ℝ] NVBPlane)
      (L : NNReal) (g : ℝ → ℝ),
      0 < r ∧ LipschitzWith L g ∧
      Ω ∩ Metric.ball p r =
        {x : NVBPlane | x ∈ Metric.ball p r ∧
          g ((e (x - p)) 0) < (e (x - p)) 1})

end SpaceTimeOptimality.Optimality
