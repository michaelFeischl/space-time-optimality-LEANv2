module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplex
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- A finite conforming tagged simplex triangulation of one Lipschitz polyhedron. -/
def HDInitial (n r : ℕ) (Ω : Set (HDPoint n)) : Type :=
  {root : Fin r → HDTaggedSimplex n //
    IsOpen Ω ∧
    Bornology.IsBounded Ω ∧
    IsConnected Ω ∧
    (∀ p ∈ frontier Ω,
      ∃ (ρ : ℝ) (ν : HDPoint n) (L : NNReal) (g : HDPoint n → ℝ),
        0 < ρ ∧ ‖ν‖ = 1 ∧ LipschitzWith L g ∧
        Ω ∩ Metric.ball p ρ =
          {x : HDPoint n | x ∈ Metric.ball p ρ ∧
            g ((x - p) - (inner ℝ (x - p) ν) • ν) <
              inner ℝ (x - p) ν}) ∧
    Ω = interior (⋃ i : Fin r, (root i).simplex.closedInterior) ∧
    (∀ i j : Fin r, i ≠ j →
      (root i).simplex.closedInterior ∩ (root j).simplex.closedInterior =
        convexHull ℝ
          (Set.range (root i).simplex.points ∩
            Set.range (root j).simplex.points)) ∧
    (∀ i j : Fin r, i ≠ j →
      (root i).simplex.closedInterior ≠ (root j).simplex.closedInterior)}

end SpaceTimeOptimality.Optimality
