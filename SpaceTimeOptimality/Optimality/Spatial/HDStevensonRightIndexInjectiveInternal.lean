module

public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonRightIndex

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

theorem rightIndex_injective {n : ℕ} (γ : Fin n) :
    Function.Injective (rightIndex γ) := by
  intro a b h
  apply Fin.ext
  simp only [rightIndex, Fin.mk.injEq] at h
  split_ifs at h <;> omega

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
