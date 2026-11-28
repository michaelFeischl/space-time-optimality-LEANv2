module

public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonLeftIndexInjectiveInternal

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

noncomputable def leftPerm (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) :=
  Equiv.ofBijective (leftIndex n)
    ⟨leftIndex_injective n, Finite.surjective_of_injective (leftIndex_injective n)⟩

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
