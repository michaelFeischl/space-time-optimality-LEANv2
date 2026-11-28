module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFEInverseMassInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedEndpointSumsInternal

/-! Charge the outgoing spatial fields on fine leaves to one inverse mass
on the reduced endpoint FE mesh. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {tEnd : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (i : Fin Q.time.slabCount) (p : {q : ℕ // 1≤q})
    (u : oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i))

/-- The reduced spatial endpoint mass carried by one fine cell. Its volume
field restricts from its actual parent, and jumps vanish at new faces. -/
noncomputable def oneDimReducedInverseCellMassInternal (T : {v : SpatialInterval // v ∈ (Q.spatial i).cells}) : ℝ :=
  let C := Q.reducedCellInternal i T
  let H := C.val.right-C.val.left
  let g := oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.reducedSpatial i) C u
  H^2*‖oneDimSubcellL2RestrictionInternal C.val T.val ((Q.reducedCellInternal_iff i T C).mp rfl) g‖^2 +
    ∑ x : (Q.spatial i).cellInteriorFaceCoordinates T, H*(oneDimFECoordinateJumpInternal p (Q.reducedSpatial i) u x.val)^2

open Classical in
/-- The sum of all fine endpoint charges is bounded by the reduced-mesh
Laplacian and the two copies of each reduced face in the actual estimator. -/
theorem oneDimReducedInverseCellMass_sum_le_internal :
    (∑ T : (Q.spatial i).cells.toFinset, oneDimReducedInverseCellMassInternal Q i p u ⟨T.val,List.mem_toFinset.mp T.property⟩) ≤
      oneDimFEInverseMassInternal p (Q.reducedSpatial i) u := by
  classical
  let R := Q.reducedSpatial i
  let cell := fun T : (Q.spatial i).cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {v // v ∈ (Q.spatial i).cells})
  let H := fun T => (Q.reducedCellInternal i (cell T)).val
  let w := fun T : SpatialInterval => T.right-T.left
  let J := oneDimFECoordinateJumpInternal p R u
  have hvol := Q.sum_reducedCell_restriction_sq_internal i (fun C => oneDimFECellLaplacianContinuousLinearInternal domain roots p R C u)
    (fun C => (w C)^2)
  have hface := Q.sum_reducedCell_faceEnergy_le_internal i J w (fun T => sub_nonneg.mpr T.left_lt_right.le)
  have hz (y : ℝ) (hy : y ∉ R.interiorFaceCoordinates) : J y = 0 := dif_neg hy
  have hfine (T : (Q.spatial i).cells.toFinset) (x : (Q.spatial i).cellInteriorFaceCoordinates (cell T)) :
      (if x.val ∈ R.interiorFaceCoordinates then w (H T)*(J x.val)^2 else 0) = w (H T)*(J x.val)^2 := by
    split
    · rfl
    · rename_i hn; simp [hz _ hn]
  change (∑ T, ∑ x : (Q.spatial i).cellInteriorFaceCoordinates (cell T),
    if x.val ∈ R.interiorFaceCoordinates then w (H T)*(J x.val)^2 else 0) ≤ _ at hface
  simp_rw [hfine] at hface
  unfold oneDimFEInverseMassInternal oneDimReducedInverseCellMassInternal oneDimFEInverseCellMassInternal
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_le_add hvol.le hface

end SpaceTimeOptimality.Optimality
