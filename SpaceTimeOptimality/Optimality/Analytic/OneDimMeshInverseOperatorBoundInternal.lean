module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFEInverseMassInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormedSpaceInstance

/-! A fixed finite FE mesh has a finite inverse-mass operator bound, with
constant allowed to depend on that mesh and polynomial degree. -/

public section

namespace SpaceTimeOptimality.Optimality

open MeasureTheory

private noncomputable def oneDimFEInverseOperatorConstant
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain roots) : ℝ := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact ∑ T : M.cells.toFinset,
    let c : {z : SpatialInterval // z ∈ M.cells} := ⟨T.val, List.mem_toFinset.mp T.property⟩
    let h := c.val.right - c.val.left
    h^2 * ‖oneDimFECellLaplacianContinuousLinearInternal domain roots p M c‖^2 +
      ∑ x : M.cellInteriorFaceCoordinates c,
        h * ‖oneDimFEFaceJumpContinuousLinearInternal domain roots p M
          ⟨x.val, ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots M c x.val).mp x.property).1⟩‖^2

private theorem oneDimFEInverseOperatorConstant_nonneg
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain roots) :
    0 ≤ oneDimFEInverseOperatorConstant p M := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  unfold oneDimFEInverseOperatorConstant
  apply Finset.sum_nonneg
  intro T _
  apply add_nonneg
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (sub_nonneg.mpr T.val.left_lt_right.le) (sq_nonneg _)

private theorem oneDimFEInverseOperatorConstant_bound
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain roots)
    (u : oneDimConformingFESpaceSubmodule domain roots p M) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    oneDimFEInverseMassInternal p M u ≤
      oneDimFEInverseOperatorConstant p M * ‖u.val‖^2 := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let cell := fun T : M.cells.toFinset =>
    (⟨T.val, List.mem_toFinset.mp T.property⟩ : {z : SpatialInterval // z ∈ M.cells})
  let h := fun T : M.cells.toFinset => T.val.right - T.val.left
  let L := fun T : M.cells.toFinset =>
    oneDimFECellLaplacianContinuousLinearInternal domain roots p M (cell T)
  let face := fun (T : M.cells.toFinset) (x : M.cellInteriorFaceCoordinates (cell T)) =>
    (⟨x.val, ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots M (cell T) x.val).mp x.property).1⟩ :
      M.interiorFaceCoordinates)
  let J := fun (T : M.cells.toFinset) (x : M.cellInteriorFaceCoordinates (cell T)) =>
    oneDimFEFaceJumpContinuousLinearInternal domain roots p M (face T x)
  have hnorm (A : oneDimConformingFESpaceSubmodule domain roots p M →L[ℝ] ℝ) :
      ‖A u‖^2 ≤ ‖A‖^2 * ‖u‖^2 := by
    calc
      _ ≤ (‖A‖ * ‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm u) 2
      _ = _ := by ring
  have hnormL (T : M.cells.toFinset) :
      ‖L T u‖^2 ≤ ‖L T‖^2 * ‖u‖^2 := by
    calc
      _ ≤ (‖L T‖ * ‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) ((L T).le_opNorm u) 2
      _ = _ := by ring
  have hcell (T : M.cells.toFinset) :
      oneDimFEInverseCellMassInternal p M u (cell T) ≤
      (h T^2 * ‖L T‖^2 +
        ∑ x : M.cellInteriorFaceCoordinates (cell T), h T * ‖J T x‖^2) * ‖u‖^2 := by
    have hface (x : M.cellInteriorFaceCoordinates (cell T)) :
        (oneDimFECoordinateJumpInternal p M u x.val)^2 ≤ ‖J T x‖^2 * ‖u‖^2 := by
      have hx := (face T x).property
      calc
        _ = ‖J T x u‖^2 := by
          simp only [J, face, oneDimFECoordinateJumpInternal, dite_eq_left hx,
            Real.norm_eq_abs, sq_abs]
        _ ≤ _ := hnorm (J T x)
    unfold oneDimFEInverseCellMassInternal
    change h T^2 * ‖L T u‖^2 +
      (∑ x : M.cellInteriorFaceCoordinates (cell T), h T * (oneDimFECoordinateJumpInternal p M u x.val)^2) ≤ _
    have hL := mul_le_mul_of_nonneg_left (hnormL T) (sq_nonneg (h T))
    have hJ := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_left (hface x) (sub_nonneg.mpr T.val.left_lt_right.le)
    rw [add_mul, Finset.sum_mul]
    exact add_le_add (by simpa only [mul_assoc] using hL) (by simpa only [mul_assoc] using hJ)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun T _ => hcell T
  change oneDimFEInverseMassInternal p M u ≤
    (∑ T : M.cells.toFinset,
      (h T^2 * ‖L T‖^2 +
        ∑ x : M.cellInteriorFaceCoordinates (cell T), h T * ‖J T x‖^2) * ‖u‖^2) at hsum
  rw [← Finset.sum_mul] at hsum
  simpa only [oneDimFEInverseOperatorConstant, cell, h, L, face, J,
    Submodule.norm_coe] using hsum

/-- Every fixed actual one-dimensional FE mesh has a finite, nonnegative
operator bound for its exact cell Laplacian and signed face-jump inverse mass.
The constant may depend on the complete ungraded mesh and degree. -/
theorem oneDimForestMesh_exists_inverseMassBound_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain roots) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ u : oneDimConformingFESpaceSubmodule domain roots p M,
        oneDimFEInverseMassInternal p M u ≤ K * ‖u.val‖^2 := by
  exact ⟨oneDimFEInverseOperatorConstant p M,
    oneDimFEInverseOperatorConstant_nonneg p M,
    oneDimFEInverseOperatorConstant_bound p M⟩

/-- One finite constant simultaneously controls all active and outgoing
reduced FE meshes of a fixed finite space-time mesh. This is a finite sum of
individual mesh constants, with no grading or family-uniform assertion. -/
theorem oneDimSpaceTimeMesh_exists_inverseMassBound_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ i : Fin Q.time.slabCount,
        ∀ v : oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i),
          oneDimFEInverseMassInternal p (Q.spatial i) v ≤ K * ‖v.val‖^2) ∧
      (∀ i : Fin Q.time.slabCount,
        ∀ v : oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i),
          oneDimFEInverseMassInternal p (Q.reducedSpatial i) v ≤ K * ‖v.val‖^2) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let A (i : Fin Q.time.slabCount) :=
    (oneDimForestMesh_exists_inverseMassBound_internal p (Q.spatial i)).choose
  let R (i : Fin Q.time.slabCount) :=
    (oneDimForestMesh_exists_inverseMassBound_internal p (Q.reducedSpatial i)).choose
  have hA (i : Fin Q.time.slabCount) :=
    (oneDimForestMesh_exists_inverseMassBound_internal p (Q.spatial i)).choose_spec
  have hR (i : Fin Q.time.slabCount) :=
    (oneDimForestMesh_exists_inverseMassBound_internal p (Q.reducedSpatial i)).choose_spec
  let K := ∑ i : Fin Q.time.slabCount, (A i + R i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => add_nonneg (hA i).1 (hR i).1
  have hAi (i : Fin Q.time.slabCount) : A i ≤ K :=
    (le_add_of_nonneg_right (hR i).1).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hA j).1 (hR j).1) (Finset.mem_univ i))
  have hRi (i : Fin Q.time.slabCount) : R i ≤ K :=
    (le_add_of_nonneg_left (hA i).1).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hA j).1 (hR j).1) (Finset.mem_univ i))
  refine ⟨K, hK, ?_, ?_⟩
  · intro i v
    exact ((hA i).2 v).trans
      (mul_le_mul_of_nonneg_right (hAi i) (sq_nonneg _))
  · intro i v
    exact ((hR i).2 v).trans
      (mul_le_mul_of_nonneg_right (hRi i) (sq_nonneg _))

end SpaceTimeOptimality.Optimality
