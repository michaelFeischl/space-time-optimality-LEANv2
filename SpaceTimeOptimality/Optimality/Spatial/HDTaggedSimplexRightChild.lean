module

public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonChildInternal

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- Published Stevenson right child: ordered vertices
`xₙ, m, x₁, …, xγ, xₙ₋₁, …, xγ₊₁`. -/
noncomputable def HDTaggedSimplex.rightChild {n : ℕ} (s : HDTaggedSimplex n) :
    HDTaggedSimplex n :=
  ⟨(HDStevensonChildInternal.rightUnordered s.simplex).reindex
      (HDStevensonChildInternal.rightPerm s.kind).symm,
    HDStevensonChildInternal.nextKind s.kind⟩

end SpaceTimeOptimality.Optimality
