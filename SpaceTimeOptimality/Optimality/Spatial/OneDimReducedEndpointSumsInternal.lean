module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedCellGeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableReducedMeshInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSubcellEnergyPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimDescendantFaceSumInternal

/-! Reassemble reduced endpoint fields from fine cells without charging a
reduced parent or a face in proportion to the number of its descendants. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (i : Fin Q.time.slabCount)

open Classical in
/-- Reindex the fine leaves of one slab by their true reduced physical parent. -/
theorem OneDimSpaceTimeMesh.sum_reducedCell_children_internal
    (g : {C : SpatialInterval // C ∈ (Q.reducedSpatial i).cells} → {T : SpatialInterval // T ∈ (Q.spatial i).cells} → ℝ) :
    let fine := fun T : (Q.spatial i).cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {v // v ∈ (Q.spatial i).cells})
    (∑ T, g (Q.reducedCellInternal i (fine T)) (fine T)) =
      ∑ C : (Q.reducedSpatial i).cells.toFinset, ∑ J : oneDimCellDescendantsInternal (Q.spatial i) C.val,
        g ⟨C.val,List.mem_toFinset.mp C.property⟩ ⟨J.val,((mem_oneDimCellDescendantsInternal _ _ _).mp J.property).1⟩ := by
  classical
  intro fine
  let C := ↥(Q.reducedSpatial i).cells.toFinset
  let T := ↥(Q.spatial i).cells.toFinset
  let Z := Σ c : C, ↥(oneDimCellDescendantsInternal (Q.spatial i) c.val)
  let parent (t : T) : C := ⟨(Q.reducedCellInternal i (fine t)).val,List.mem_toFinset.mpr (Q.reducedCellInternal i (fine t)).property⟩
  let child (z : Z) : T := ⟨z.2.val,List.mem_toFinset.mpr ((mem_oneDimCellDescendantsInternal _ _ _).mp z.2.property).1⟩
  have hpar (z : Z) : z.1 = parent (child z) := by
    apply Subtype.ext
    exact congrArg (fun C : {v : SpatialInterval // v ∈ (Q.reducedSpatial i).cells} => C.val) ((Q.reducedCellInternal_iff i (fine (child z)) ⟨z.1.val,List.mem_toFinset.mp z.1.property⟩).mpr
      ((mem_oneDimCellDescendantsInternal _ _ _).mp z.2.property).2)
  let E : Z ≃ T := {
    toFun := child
    invFun := fun t => ⟨parent t,⟨t.val,(mem_oneDimCellDescendantsInternal _ _ _).mpr
      ⟨List.mem_toFinset.mp t.property,(Q.reducedCellInternal_iff i (fine t) _).mp rfl⟩⟩⟩
    left_inv := fun z => by
      apply Sigma.ext (hpar z).symm
      exact (Subtype.heq_iff_coe_eq (fun v => Iff.of_eq
        (congrArg (fun c : C => v ∈ oneDimCellDescendantsInternal (Q.spatial i) c.val) (hpar z).symm))).mpr rfl
    right_inv := fun t => Subtype.ext rfl }
  let G := fun z : Z => g ⟨z.1.val,List.mem_toFinset.mp z.1.property⟩ (fine (child z))
  calc
    _ = ∑ z : Z, G z := (Fintype.sum_equiv E G _ fun z => congrArg (fun c : C => g ⟨c.val,List.mem_toFinset.mp c.property⟩ (fine (child z))) (hpar z)).symm
    _ = _ := Fintype.sum_sigma G

open Classical in
/-- The reduced Laplacian restricted to every fine leaf has exactly its
original weighted squared energy after summing the entire spatial mesh. -/
theorem OneDimSpaceTimeMesh.sum_reducedCell_restriction_sq_internal
    (F : (C : {v : SpatialInterval // v ∈ (Q.reducedSpatial i).cells}) → Lp ℝ 2 (volume.restrict C.val.oneDimClosedCell))
    (w : SpatialInterval → ℝ) :
    let fine := fun T : (Q.spatial i).cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {v // v ∈ (Q.spatial i).cells})
    let parent := fun T => Q.reducedCellInternal i (fine T)
    (∑ T, w (parent T).val * ‖oneDimSubcellL2RestrictionInternal (parent T).val T.val
      ((Q.reducedCellInternal_iff i (fine T) _).mp rfl) (F (parent T))‖^2) =
      ∑ C : (Q.reducedSpatial i).cells.toFinset, w C.val * ‖F ⟨C.val,List.mem_toFinset.mp C.property⟩‖^2 := by
  classical
  intro fine parent
  let g (C : {v // v ∈ (Q.reducedSpatial i).cells}) (T : {v // v ∈ (Q.spatial i).cells}) :=
    if h : T.val.oneDimClosedCell ⊆ C.val.oneDimClosedCell then
      w C.val * ‖oneDimSubcellL2RestrictionInternal C.val T.val h (F C)‖^2 else 0
  calc
    _ = ∑ T, g (parent T) (fine T) := Finset.sum_congr rfl fun T _ => (dif_pos ((Q.reducedCellInternal_iff i (fine T) _).mp rfl)).symm
    _ = _ := Q.sum_reducedCell_children_internal i g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      let c := (⟨C.val,List.mem_toFinset.mp C.property⟩ : {v // v ∈ (Q.reducedSpatial i).cells})
      rw [oneDimSubcellL2_energy_partition_internal (Q.reducedSpatial_refines_current_internal i) c (F c),Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => dif_pos (oneDimCellDescendants_subset_internal _ _ _ J.property)

open Classical in
/-- Inherited endpoint fluxes are charged only on the two reduced physical
owners. A reduced face can occur at most once inside each reduced parent. -/
theorem OneDimSpaceTimeMesh.sum_reducedCell_faceEnergy_le_internal
    (J : ℝ → ℝ) (w : SpatialInterval → ℝ) (hw : ∀ T, 0 ≤ w T) :
    let fine := fun T : (Q.spatial i).cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {v // v ∈ (Q.spatial i).cells})
    let parent := fun T => Q.reducedCellInternal i (fine T)
    (∑ T, ∑ x : (Q.spatial i).cellInteriorFaceCoordinates (fine T),
        if x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates then w (parent T).val*(J x.val)^2 else 0) ≤
      ∑ C : (Q.reducedSpatial i).cells.toFinset, ∑ x : (Q.reducedSpatial i).cellInteriorFaceCoordinates ⟨C.val,List.mem_toFinset.mp C.property⟩,
        w C.val*(J x.val)^2 := by
  classical
  intro fine parent
  let g (C : {v // v ∈ (Q.reducedSpatial i).cells}) (T : {v // v ∈ (Q.spatial i).cells}) :=
    ∑ x : (Q.spatial i).cellInteriorFaceCoordinates T,
      if x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates then w C.val*(J x.val)^2 else 0
  apply (Q.sum_reducedCell_children_internal i g).le.trans
  apply Finset.sum_le_sum
  intro C _
  let c := (⟨C.val,List.mem_toFinset.mp C.property⟩ : {v // v ∈ (Q.reducedSpatial i).cells})
  let D := oneDimCellDescendantsInternal (Q.spatial i) C.val
  have hU (T : D) := ((mem_oneDimCellDescendantsInternal _ _ _).mp T.property).1
  have hT (T : D) := ((mem_oneDimCellDescendantsInternal _ _ _).mp T.property).2
  exact (Q.reducedSpatial i).sum_descendant_face_le_internal (Q.spatial i) c D hU hT
    (fun _ x => if x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates then w C.val*(J x.val)^2 else 0)
    (fun x => w C.val*(J x.val)^2) (fun _ _ hx => if_neg hx)
    (fun _ _ hx => (if_pos hx).le) (fun x => mul_nonneg (hw _) (sq_nonneg _))

end SpaceTimeOptimality.Optimality
