module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimMeshInverseEstimatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestSpatialEnergyPartitionInternal

/-! The purely spatial part of the inverse estimates, evaluated on an actual
finite-element value. Its time integral can be summed over the physical leaves. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}}
    (p : {q : ℕ // 1≤q}) (M : OneDimForestMesh domain roots)

open Classical in
/-- The genuine signed flux at an interior coordinate, and zero elsewhere. -/
noncomputable def oneDimFECoordinateJumpInternal
    (u : oneDimConformingFESpaceSubmodule domain roots p M) (y : ℝ) : ℝ :=
  if hy : y ∈ M.interiorFaceCoordinates then oneDimFEFaceJumpContinuousLinearInternal domain roots p M ⟨y,hy⟩ u else 0

/-- Weighted Laplacian and squared signed face jumps of one FE slice on a cell. -/
noncomputable def oneDimFEInverseCellMassInternal
    (u : oneDimConformingFESpaceSubmodule domain roots p M) (T : {c : SpatialInterval // c ∈ M.cells}) : ℝ :=
  let h := T.val.right-T.val.left
  h^2*‖oneDimFECellLaplacianContinuousLinearInternal domain roots p M T u‖^2 +
    ∑ x : M.cellInteriorFaceCoordinates T, h*(oneDimFECoordinateJumpInternal p M u x.val)^2

open Classical in
/-- Sum of the spatial slice energies on the active FE mesh. -/
noncomputable def oneDimFEInverseMassInternal (u : oneDimConformingFESpaceSubmodule domain roots p M) : ℝ :=
  ∑ T : M.cells.toFinset, oneDimFEInverseCellMassInternal p M u ⟨T.val,List.mem_toFinset.mp T.property⟩

open Classical in
theorem oneDimFEInverseMass_le_internal
    (ρ : ℝ) (hρ : 0≤ρ) (hcomp : ∀ a b, M.AreAdjacentCells a b → a.right-a.left ≤ ρ*(b.right-b.left))
    (u : oneDimConformingFESpaceSubmodule domain roots p M) :
    oneDimFEInverseMassInternal p M u ≤
      (heatTemporalInverseSquaredConstantInternal (p.val-1)+4*(1+ρ)*(p.val:ℝ)^2)*
      ∑ T : M.cells.toFinset, oneDimFECellDerivativeEnergyInternal p M u ⟨T.val,List.mem_toFinset.mp T.property⟩ :=
  oneDimFEMesh_weighted_laplacian_faces_le_internal p M u ρ hρ hcomp

theorem oneDimFEInverseCellMass_continuous_internal
    (T : {c : SpatialInterval // c ∈ M.cells}) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    Continuous (fun u : oneDimConformingFESpaceSubmodule domain roots p M => oneDimFEInverseCellMassInternal p M u T) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  have hj (x : M.cellInteriorFaceCoordinates T) :
      Continuous (fun u : oneDimConformingFESpaceSubmodule domain roots p M => oneDimFECoordinateJumpInternal p M u x.val) := by
    have hx := ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots M T _).mp x.property).1
    simpa only [oneDimFECoordinateJumpInternal,dite_eq_left hx] using
      (oneDimFEFaceJumpContinuousLinearInternal domain roots p M ⟨x.val,hx⟩).continuous
  exact (continuous_const.mul ((oneDimFECellLaplacianContinuousLinearInternal domain roots p M T).continuous.norm.pow 2)).add
    (continuous_finsetSum _ fun x _ => continuous_const.mul ((hj x).pow 2))

open Classical in
/-- On any continuous time curve of actual FE slices, summation commutes with
the time integral of the physical spatial inverse mass. -/
theorem oneDimFEInverseMass_integral_internal
    (a b : ℝ) (F : ℝ → oneDimConformingFESpaceSubmodule domain roots p M)
    (hF : letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      Continuous F) :
    (∑ T : M.cells.toFinset, ∫ t in a..b, oneDimFEInverseCellMassInternal p M (F t) ⟨T.val,List.mem_toFinset.mp T.property⟩) =
      ∫ t in a..b, oneDimFEInverseMassInternal p M (F t) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  exact (intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun (T : M.cells.toFinset) t => oneDimFEInverseCellMassInternal p M (F t) ⟨T.val,List.mem_toFinset.mp T.property⟩)
    (fun T _ => ((oneDimFEInverseCellMass_continuous_internal p M _).comp hF).intervalIntegrable ..)).symm

/-- The time integral of a cell mass is its actual weighted cell and face
integrals, with the signed flux evaluated on the selected temporal curve. -/
theorem oneDimFEInverseCellMass_integral_formula_internal
    (T : {z : SpatialInterval // z ∈ M.cells}) (a b : ℝ) (F : ℝ → oneDimConformingFESpaceSubmodule domain roots p M)
    (hF : letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      Continuous F) :
    let h := T.val.right-T.val.left
    let L := oneDimFECellLaplacianContinuousLinearInternal domain roots p M T
    (∫ t in a..b, oneDimFEInverseCellMassInternal p M (F t) T) =
      h^2*(∫ t in a..b, ‖L (F t)‖^2) +
      ∑ x : M.cellInteriorFaceCoordinates T, h*(∫ t in a..b, (oneDimFECoordinateJumpInternal p M (F t) x.val)^2) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro h L
  let J (x : M.cellInteriorFaceCoordinates T) (t : ℝ) := oneDimFECoordinateJumpInternal p M (F t) x.val
  have hJ (x : M.cellInteriorFaceCoordinates T) : Continuous (J x) := by
    have hx := ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots M T _).mp x.property).1
    simpa only [J,oneDimFECoordinateJumpInternal,dite_eq_left hx,Function.comp_def] using
      (oneDimFEFaceJumpContinuousLinearInternal domain roots p M ⟨x.val,hx⟩).continuous.comp hF
  have hj (x) : Continuous (fun t => h*(J x t)^2) := continuous_const.mul ((hJ x).pow 2)
  change (∫ t in a..b, h^2*‖L (F t)‖^2 + ∑ x, h*(J x t)^2) = _
  rw [intervalIntegral.integral_add (f := fun t => h^2*‖L (F t)‖^2) (g := fun t => ∑ x, h*(J x t)^2)
    ((continuous_const.mul ((L.continuous.comp hF).norm.pow 2)).intervalIntegrable ..)
    ((continuous_finsetSum _ fun x _ => hj x).intervalIntegrable ..),
    intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun x t => h*(J x t)^2) (fun x _ => (hj x).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul,J]

end SpaceTimeOptimality.Optimality
