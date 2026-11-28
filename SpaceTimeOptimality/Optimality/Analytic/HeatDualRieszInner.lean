module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-! The dual Hilbert inner product used in the load derivative projector
retains the operator norm of the model's real strong dual. -/

@[expose] public section

open TopologicalSpace Set

namespace SpaceTimeOptimality.Optimality

/-- Transport the real energy inner product by the inverse Riesz isometry,
retaining the existing operator norm and vector-space operations. -/
noncomputable def heatDualRieszInnerInternal (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : InnerProductSpace ℝ (StrongDual ℝ E) := by
  let e := (InnerProductSpace.toDual ℝ E).symm
  exact {
    (inferInstance : NormedSpace ℝ (StrongDual ℝ E)) with
    inner := fun f g => inner ℝ (e f) (e g)
    norm_sq_eq_re_inner := fun f => by
      rw [← e.norm_map f]
      exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (e f)
    conj_inner_symm := fun f g => inner_conj_symm _ _
    add_left := fun f g h => by rw [map_add, inner_add_left]
    smul_left := fun f g r => by simp [real_inner_smul_left]
  }

end SpaceTimeOptimality.Optimality
