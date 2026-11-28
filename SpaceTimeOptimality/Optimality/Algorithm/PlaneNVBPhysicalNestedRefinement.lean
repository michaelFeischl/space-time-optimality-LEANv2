module

public import SpaceTimeOptimality.Optimality.Semantics.EqualChildSlab
public import SpaceTimeOptimality.Optimality.Semantics.TimeSuccessor
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellIndex
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties

/-! Outputs of one planar nested refinement for a specified mixed marking. -/
public section
open Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Perform the source requests, inherit a conforming closure onto
the exact time children, and overlay the required uniform floors. The two
alternatives allow the source's child and parent orders of floor completion. -/
@[expose] def IsPlaneNVBPhysicalNestedRefinement
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {d : ℕ // 2≤d}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (S : Finset (Fin P.time.slabCount ⊕ (Σ i : Fin P.time.slabCount,Fin (P.spatial i).val.leafNodes.length))) : Prop := by
  classical
  let marked := Finset.univ.filter (fun i : Fin P.time.slabCount => Sum.inl i∈S)
  let force := fun i j : Fin P.time.slabCount => P.time.successor i=some j ∧
    Cg.val*P.time.slabLength i<(temporalSubdivisionCount k : ℝ)*P.time.slabLength j
  let marks := Finset.univ.filter (fun j : Fin P.time.slabCount =>
    ∃ i∈marked,Relation.ReflTransGen force i j)
  let requests (i : Fin P.time.slabCount) : Finset (PlaneNVBNode r) :=
    (Finset.univ.filter (fun q : (Σ l : Fin P.time.slabCount,Fin (P.spatial l).val.leafNodes.length) =>
      Sum.inr q∈S)).biUnion fun q =>
        let cell := (P.spatial q.1).val.leafNodes.get q.2
        let reduced := planeNVBReducedSpatialInternal P.time P.spatial q.1
        let old := reduced.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial q.1 q.2)
        (if q.1=i then {cell} else ∅) ∪
          (if (q.1=i ∨ P.time.successor q.1=some i) ∧ old∈(P.spatial i).val.leafNodes then {old} else ∅)
  let previous (q : Fin Q.time.slabCount) : Fin Q.time.slabCount :=
    if 0<q.val then ⟨q.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩ else q
  let floor (q : Fin Q.time.slabCount) :=
    a.slabFloor 0 ⟨1,le_rfl⟩ Cr ⟨Q.time.slabLength q,Q.time.slabLength_pos q⟩
  let Ref := Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))
  exact (∀ i∈marks,∀ b : Fin (temporalSubdivisionCount k),∃ q,Q.time.slab q=P.time.equalChildSlab i k b) ∧
  (∀ i∉marks,∃ q,Q.time.slab q=P.time.slab i) ∧
  ∃ (parent : Fin Q.time.slabCount → Fin P.time.slabCount)
    (M : Fin P.time.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a),
    (∀ q,Q.time.slab q⊆P.time.slab (parent q)) ∧
    (∀ i,Ref (P.spatial i) (M i) ∧
      (requests i=∅ → M i=P.spatial i) ∧
      ∀ z∈requests i,PlaneNVBTree.isInternalAt ((M i).val.refinement z.root) z.path) ∧
    ((∀ q,Q.spatial q=(((M (parent q)).overlay (floor q)).overlay (floor (previous q)))) ∨
      ∃ M' : Fin P.time.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
        (∀ q,Q.spatial q=M' (parent q)) ∧
        ∀ i,
          let contains := fun V => Ref (M i) V ∧ ∀ q,parent q=i →
            Ref (floor q) V ∧
            Ref (floor (previous q)) V
          contains (M' i) ∧ ∀ V,contains V → Ref (M' i) V)

end SpaceTimeOptimality.Optimality
