module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPricedComparisonPatchesInternal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A comparison leaf's error is counted once above that leaf and the
original physical weights take over below it. -/

public section

open Set Classical

namespace SpaceTimeOptimality.Optimality

private def pricedNode (A : BinaryTree Unit) (p : List Bool) : Prop :=
  p∈OneDimTreeRefines.internalPaths A ∨ p∈OneDimForestMesh.cells.leafPaths A

private theorem pricedNode_root (A : BinaryTree Unit) : pricedNode A [] := by
  cases A with
  | nil => right; simp [OneDimForestMesh.cells.leafPaths]
  | node _ L R => left; exact OneDimTreeRefines.mem_internalPaths_node_root L R

private theorem pricedNode_cons (L R : BinaryTree Unit) (b : Bool) (p : List Bool) :
    pricedNode (.node () L R) (b::p) ↔ pricedNode (if b then R else L) p := by
  cases b <;> simp [pricedNode,OneDimTreeRefines.mem_internalPaths_node_false,
    OneDimTreeRefines.mem_internalPaths_node_true,OneDimForestMesh.cells.leafPaths]

private theorem pricedNode_child (A : BinaryTree Unit) (p : List Bool) (b : Bool)
    (hp : p∈OneDimTreeRefines.internalPaths A) : pricedNode A (p++[b]) := by
  induction A generalizing p with
  | nil => simp [OneDimTreeRefines.internalPaths] at hp
  | node _ L R ihL ihR =>
    cases p with
    | nil => exact (pricedNode_cons ..).mpr (pricedNode_root _)
    | cons side tail =>
      cases side with
      | false => exact (pricedNode_cons ..).mpr (ihL _ ((OneDimTreeRefines.mem_internalPaths_node_false ..).mp hp))
      | true => exact (pricedNode_cons ..).mpr (ihR _ ((OneDimTreeRefines.mem_internalPaths_node_true ..).mp hp))

private theorem pricedNode_of_refines {A B : BinaryTree Unit} (h : OneDimTreeRefines A B)
    (p : List Bool) (hp : p∈OneDimForestMesh.cells.leafPaths A) : pricedNode B p := by
  induction h generalizing p with
  | leaf B =>
    have he : p=[] := by simpa [OneDimForestMesh.cells.leafPaths] using hp
    exact he ▸ pricedNode_root B
  | node _ _ hl hr =>
    simp only [OneDimForestMesh.cells.leafPaths,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact (pricedNode_cons ..).mpr (hl _ hq)
    · exact (pricedNode_cons ..).mpr (hr _ hq)

namespace OneDimForestMesh

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
local notation "Mesh" => OneDimForestMesh domain roots

private theorem physical_node (S : Mesh) (i : Fin roots.val) (p : List Bool) (h : pricedNode (S.refinement i) p) :
    domain.oneDimForestCell roots i p∈S.internalCells ∨ domain.oneDimForestCell roots i p∈S.cells := by
  rcases h with h|h
  · exact Or.inl ((S.mem_internalCells_iff _).mpr ⟨i,p,h,rfl⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨p,h,rfl⟩⟩)

private theorem child_node (S : Mesh) (s : SpatialInterval) (hs : s∈S.internalCells) (b : Bool) :
    s.midpointChild b∈S.internalCells ∨ s.midpointChild b∈S.cells := by
  obtain ⟨i,p,hp,rfl⟩ := (S.mem_internalCells_iff _).mp hs
  rw [← domain.oneDimForestCell_append_singleton]
  exact physical_node S i _ (pricedNode_child _ p b hp)

private theorem old_leaf_node {N S : Mesh} (h : N.Refines S) (s : SpatialInterval) (hs : s∈N.cells) :
    s∈S.internalCells ∨ s∈S.cells := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact physical_node S i p (pricedNode_of_refines ((N.refines_iff_structurallyRefines S).mp h i) p hp)

private noncomputable def priceAtom (S : Mesh) (w : SpatialInterval → NNReal) (t : SpatialInterval) : NNReal :=
  ∑ B∈S.cells.toFinset, if (B.left+B.right)/2∈Ioc t.left t.right then w B else 0

private theorem priceAtom_children (S : Mesh) (w : SpatialInterval → NNReal) (t : SpatialInterval) :
    priceAtom S w (t.midpointChild false)+priceAtom S w (t.midpointChild true)=priceAtom S w t := by
  classical
  unfold priceAtom
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  let x := (B.left+B.right)/2
  let m := (t.left+t.right)/2
  have hleft : (t.midpointChild false).left=t.left := rfl
  have hmid : (t.midpointChild false).right=m := rfl
  have hmid' : (t.midpointChild true).left=m := rfl
  have hright : (t.midpointChild true).right=t.right := rfl
  rw [hleft,hmid,hmid',hright]
  change (if x∈Ioc t.left m then w B else 0)+(if x∈Ioc m t.right then w B else 0)=_
  have htm : t.left<m := by dsimp [m]; linarith [t.left_lt_right]
  have hmt : m<t.right := by dsimp [m]; linarith [t.left_lt_right]
  by_cases h : x∈Ioc t.left t.right
  · rcases le_or_gt x m with hle|hlt
    · simp [show x∈Ioc t.left m from ⟨h.1,hle⟩,show x∉Ioc m t.right from fun h => h.1.not_ge hle,← show x=(B.left+B.right)/2 from rfl,h]
    · simp [show x∉Ioc t.left m from fun h => hlt.not_ge h.2,show x∈Ioc m t.right from ⟨hlt,h.2⟩,← show x=(B.left+B.right)/2 from rfl,h]
  · have h₁ : x∉Ioc t.left m := fun hx => h ⟨hx.1,hx.2.trans hmt.le⟩
    have h₂ : x∉Ioc m t.right := fun hx => h ⟨htm.trans hx.1,hx.2⟩
    simp [h₁,h₂,← show x=(B.left+B.right)/2 from rfl,h]

private theorem priceAtom_leaf (S : Mesh) (w : SpatialInterval → NNReal) (t : SpatialInterval) (ht : t∈S.cells) :
    priceAtom S w t=w t := by
  unfold priceAtom
  rw [Finset.sum_eq_single t]
  · rw [if_pos (show (t.left+t.right)/2∈Ioc t.left t.right by constructor <;> linarith [t.left_lt_right])]
  · intro b hb hbt
    apply if_neg
    intro hx
    let x := (b.left+b.right)/2
    have hbI : x∈Ioo b.left b.right := by dsimp [x]; constructor <;> linarith [b.left_lt_right]
    rcases S.cells_intersection_endpoint b t (List.mem_toFinset.mp hb) ht hbt x ⟨hbI.1.le,hbI.2.le⟩ ⟨hx.1.le,hx.2⟩ with h|h
    · exact hbI.2.ne h.2
    · exact hbI.1.ne (h.2.trans h.1).symm
  · exact fun h => (h (List.mem_toFinset.mpr ht)).elim

/-- At internal comparator nodes use the total weight of descendant
comparison leaves. Below comparator leaves use the actual search weight. -/
noncomputable def pricedComparisonMassInternal (S : Mesh) (w : SpatialInterval → NNReal) (t : SpatialInterval) : NNReal :=
  if t∈S.internalCells then priceAtom S w t else w t

theorem pricedComparisonMass_outside_internal (S : Mesh) (w : SpatialInterval → NNReal)
    (t : SpatialInterval) (h : t∉S.internalCells) : S.pricedComparisonMassInternal w t=w t := if_neg h

private theorem mass_node (S : Mesh) (w : SpatialInterval → NNReal) (t : SpatialInterval)
    (h : t∈S.internalCells ∨ t∈S.cells) : S.pricedComparisonMassInternal w t=priceAtom S w t := by
  by_cases ht : t∈S.internalCells
  · exact if_pos ht
  · exact (if_neg ht).trans (priceAtom_leaf S w t (h.resolve_left ht)).symm

theorem pricedComparisonMass_midpoint_internal (S N : Mesh) (w : SpatialInterval → NNReal)
    (t : SpatialInterval) (ht : t∈N.cells)
    (hsub : w (t.midpointChild false)+w (t.midpointChild true)≤w t) :
    S.pricedComparisonMassInternal w (t.midpointChild false)+S.pricedComparisonMassInternal w (t.midpointChild true)≤S.pricedComparisonMassInternal w t := by
  by_cases h : t∈S.internalCells
  · rw [mass_node S w t (.inl h),mass_node S w _ (child_node S t h false),mass_node S w _ (child_node S t h true), priceAtom_children]
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
    have hc (b) := fun hc => h (S.internalCell_parent_of_midpointChild i p b hc)
    simpa only [pricedComparisonMass_outside_internal S w _ h,pricedComparisonMass_outside_internal S w _ (hc false),
      pricedComparisonMass_outside_internal S w _ (hc true)] using hsub

/-- Before any search steps the comparison weights on a coarser forest
sum to at most the error on the prescribed comparison leaves. -/
theorem pricedComparisonMass_initial_le_internal {N S : Mesh} (href : N.Refines S) (w : SpatialInterval → NNReal) :
    (∑ t∈N.cells.toFinset,S.pricedComparisonMassInternal w t)≤∑ b∈S.cells.toFinset,w b := by
  classical
  calc
    _ = ∑ t∈N.cells.toFinset,priceAtom S w t := Finset.sum_congr rfl fun t ht =>
      mass_node S w t (old_leaf_node href t (List.mem_toFinset.mp ht))
    _ = ∑ b∈S.cells.toFinset,∑ t∈N.cells.toFinset,if (b.left+b.right)/2∈Ioc t.left t.right then w b else 0 := by
      unfold priceAtom
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      let x := (b.left+b.right)/2
      by_cases hx : ∃ t∈N.cells,x∈Ioc t.left t.right
      · obtain ⟨t,ht,hit⟩ := hx
        rw [Finset.sum_eq_single t]
        · exact (if_pos hit).le
        · intro c hc hct
          apply if_neg
          intro hic
          rcases N.cells_intersection_endpoint c t (List.mem_toFinset.mp hc) ht hct x
            ⟨hic.1.le,hic.2⟩ ⟨hit.1.le,hit.2⟩ with h|h
          · exact hit.1.ne (h.2.trans h.1).symm
          · exact hic.1.ne (h.2.trans h.1).symm
        · exact fun h => (h (List.mem_toFinset.mpr ht)).elim
      · have hz t (ht : t∈N.cells.toFinset) : x∉Ioc t.left t.right :=
          fun h => hx ⟨t,List.mem_toFinset.mp ht,h⟩
        rw [Finset.sum_eq_zero (fun t ht => if_neg (hz t ht))]
        exact zero_le

end OneDimForestMesh

end SpaceTimeOptimality.Optimality
