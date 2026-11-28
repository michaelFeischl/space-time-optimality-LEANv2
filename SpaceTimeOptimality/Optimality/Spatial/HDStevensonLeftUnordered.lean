module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplex
public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonHalfUnit

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

noncomputable def leftUnordered {n : ℕ} (s : Affine.Simplex ℝ (HDPoint n) n) :
    Affine.Simplex ℝ (HDPoint n) n :=
  let w : Fin (n + 1) → Units ℝ := fun i => if i = Fin.last n then halfUnit else 1
  ⟨fun i => AffineMap.lineMap (s.points 0) (s.points i) (w i : ℝ),
    s.independent.units_lineMap 0 w⟩

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
