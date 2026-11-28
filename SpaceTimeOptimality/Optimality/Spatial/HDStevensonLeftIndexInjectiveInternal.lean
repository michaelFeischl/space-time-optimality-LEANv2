module

public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonLeftIndex

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

theorem leftIndex_injective (n : ℕ) : Function.Injective (leftIndex n) := by
  intro a b h
  apply Fin.ext
  simp only [leftIndex, Fin.mk.injEq] at h
  split_ifs at h <;> omega

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
