module

public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonRightIndexInjectiveInternal

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

noncomputable def rightPerm {n : ℕ} (γ : Fin n) : Fin (n + 1) ≃ Fin (n + 1) :=
  Equiv.ofBijective (rightIndex γ)
    ⟨rightIndex_injective γ, Finite.surjective_of_injective (rightIndex_injective γ)⟩

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
