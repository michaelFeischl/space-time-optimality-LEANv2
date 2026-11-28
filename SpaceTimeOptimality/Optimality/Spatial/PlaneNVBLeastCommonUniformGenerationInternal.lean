module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorBudgetInternal
import Mathlib.Data.Nat.Find

/-! The least qualifying spatial generation depends only on the initial meshes. -/
public section
namespace SpaceTimeOptimality.Optimality

/-- There is exactly one least uniform generation refining every spatial mesh
in a finite initial family. Fixing it once prevents its choice from depending
on the data or the coarsening phase. -/
theorem PlaneNVBInitialV2.existsUnique_leastCommonUniformGeneration_internal
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) {ι : Type*} [Fintype ι]
    (M : ι → PlaneNVBMeshV2 Ω r a) :
    let qualifies := fun g : ℕ => ∀ i,
      Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (M i) (PlaneNVBMeshV2.fullGeneration a g)
    ∃! g : ℕ,qualifies g ∧ ∀ h,qualifies h → g≤h := by
  classical
  intro qualifies
  have existsGen : ∃ g,qualifies g := a.exists_commonUniformGeneration_internal M
  have least : ∀ h,qualifies h → Nat.find existsGen≤h := fun _ ok => Nat.find_min' existsGen ok
  exact ⟨Nat.find existsGen,⟨Nat.find_spec existsGen,least⟩,
    fun h good => le_antisymm (good.2 _ (Nat.find_spec existsGen)) (least h good.1)⟩

end SpaceTimeOptimality.Optimality
