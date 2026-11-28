module

public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonChildInternal

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- Published Stevenson left child: ordered vertices `x₀, m, x₁, …, xₙ₋₁`,
where `m` is the midpoint of the first and last parent vertices. -/
noncomputable def HDTaggedSimplex.leftChild {n : ℕ} (s : HDTaggedSimplex n) :
    HDTaggedSimplex n :=
  ⟨(HDStevensonChildInternal.leftUnordered s.simplex).reindex
      (HDStevensonChildInternal.leftPerm n).symm,
    HDStevensonChildInternal.nextKind s.kind⟩

end SpaceTimeOptimality.Optimality
