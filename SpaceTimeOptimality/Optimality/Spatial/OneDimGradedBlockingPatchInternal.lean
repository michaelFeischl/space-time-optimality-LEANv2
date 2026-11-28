module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedMidpointCellsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestTwoToOneGraded
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGeneration
import Mathlib.Order.Preorder.Finite
import Mathlib.Logic.Relation

/-! A strictly coarser physical neighbor blocks a singleton midpoint split
under the source's two-to-one grading rule. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- If a listed physical leaf has a strictly longer adjacent leaf, bisecting
that leaf alone cannot produce a two-to-one graded mesh. This detects the
source's coarser blocking neighbor without presupposing an executable patch. -/
theorem OneDimForestMesh.strictlyLongerNeighbor_blocks_singletonSplit_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (a b : SpatialInterval)
    (hab : N.AreAdjacentCells a b)
    (hlen : a.right - a.left < b.right - b.left) :
    ¬ (N.splitMarkedCellsInternal {a}).IsTwoToOneGraded := by
  classical
  intro hgraded
  obtain ⟨ha,hb,hadj⟩ := hab
  have hba : b ≠ a := by
    intro h
    subst b
    exact (lt_irrefl _ hlen)
  have hbnew : b ∈ (N.splitMarkedCellsInternal {a}).cells := by
    rw [N.cells_splitMarkedCellsInternal]
    exact List.mem_flatMap.mpr ⟨b,hb,by simp [hba]⟩
  rcases hadj with hright | hleft
  · have hanew : a.midpointChild true ∈ (N.splitMarkedCellsInternal {a}).cells := by
      rw [N.cells_splitMarkedCellsInternal]
      exact List.mem_flatMap.mpr ⟨a,ha,by simp⟩
    have hadjnew : (N.splitMarkedCellsInternal {a}).AreAdjacentCells
        (a.midpointChild true) b := by
      refine ⟨hanew,hbnew,Or.inl ?_⟩
      simpa [SpatialInterval.midpointChild] using hright
    have hbound := (hgraded (a.midpointChild true) b hadjnew).2
    rw [a.midpointChild_length] at hbound
    linarith
  · have hanew : a.midpointChild false ∈ (N.splitMarkedCellsInternal {a}).cells := by
      rw [N.cells_splitMarkedCellsInternal]
      exact List.mem_flatMap.mpr ⟨a,ha,by simp⟩
    have hadjnew : (N.splitMarkedCellsInternal {a}).AreAdjacentCells
        (a.midpointChild false) b := by
      refine ⟨hanew,hbnew,Or.inr ?_⟩
      simpa [SpatialInterval.midpointChild] using hleft
    have hbound := (hgraded (a.midpointChild false) b hadjnew).2
    rw [a.midpointChild_length] at hbound
    linarith

/-- Following strictly longer adjacent physical leaves always reaches a
terminal leaf in the finite current forest. This proves termination of the
blocking-neighbor descent, independently of any tie rule. -/
theorem OneDimForestMesh.exists_terminal_longerNeighbor_chain_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (a : SpatialInterval)
    (ha : a ∈ N.cells) :
    ∃ b : SpatialInterval, b ∈ N.cells ∧
      Relation.ReflTransGen
        (fun x y => N.AreAdjacentCells x y ∧
          x.right - x.left < y.right - y.left) a b ∧
      ∀ c : SpatialInterval, N.AreAdjacentCells b c →
        ¬ (b.right - b.left < c.right - c.left) := by
  classical
  let R : SpatialInterval → SpatialInterval → Prop :=
    fun x y => N.AreAdjacentCells x y ∧
      x.right - x.left < y.right - y.left
  let S : Set SpatialInterval :=
    {c | c ∈ N.cells ∧ Relation.ReflTransGen R a c}
  have hfinite : S.Finite :=
    N.cells.toFinset.finite_toSet.subset (fun c hc => List.mem_toFinset.mpr hc.1)
  have hnonempty : S.Nonempty := ⟨a,ha,Relation.ReflTransGen.refl⟩
  obtain ⟨b,hb,hmax⟩ :=
    hfinite.exists_maximalFor (fun c : SpatialInterval => c.right - c.left) S hnonempty
  refine ⟨b,hb.1,hb.2,?_⟩
  intro c hbc hlt
  have hc : c ∈ S :=
    ⟨hbc.2.1, Relation.ReflTransGen.tail hb.2 ⟨hbc,hlt⟩⟩
  exact (not_lt_of_ge (hmax hc hlt.le)) hlt

end SpaceTimeOptimality.Optimality
