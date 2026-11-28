module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEPhysicalInverseEstimatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPairedFaceSumInternal

/-! The weighted Laplacian and all incident jumps of an actual finite-element
function, summed over a physical interval mesh. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (p : {n : ℕ // 1 ≤ n}) (M : OneDimForestMesh domain roots)
    (u : oneDimConformingFESpaceSubmodule domain roots p M)

open Classical in
/-- On a mesh with adjacent length ratio at most ρ, the complete spatial
inverse estimate counts both copies of each face and all volume residuals. -/
theorem oneDimFEMesh_weighted_laplacian_faces_le_internal
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcomp : ∀ a b, M.AreAdjacentCells a b → a.right-a.left ≤ ρ*(b.right-b.left)) :
    let cell := fun T : M.cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {c // c ∈ M.cells})
    let J := fun y => if hy : y ∈ M.interiorFaceCoordinates then oneDimFEFaceJumpContinuousLinearInternal domain roots p M ⟨y,hy⟩ u else 0
    (∑ T : M.cells.toFinset, ((T.val.right-T.val.left)^2 * ‖oneDimFECellLaplacianContinuousLinearInternal domain roots p M (cell T) u‖^2 +
      ∑ y : M.cellInteriorFaceCoordinates (cell T), (T.val.right-T.val.left)*(J y.val)^2)) ≤
      (heatTemporalInverseSquaredConstantInternal (p.val-1) + 4*(1+ρ)*(p.val:ℝ)^2)*
        ∑ T : M.cells.toFinset, oneDimFECellDerivativeEnergyInternal p M u (cell T) := by
  classical
  intro cell J
  let e := fun T : M.cells.toFinset => oneDimFECellDerivativeEnergyInternal p M u (cell T)
  have he (T) : 0 ≤ e T := integral_nonneg fun _ => sq_nonneg _
  let w := fun T : SpatialInterval => T.right-T.left
  let O := M.interiorFaceOwnersInternal
  let d := 2*(1+ρ)*(p.val:ℝ)^2
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one hρ)) (sq_nonneg _)
  have hp (x : M.interiorFaceCoordinates) :
      w (O x).1.val*(J x.val)^2 + w (O x).2.val*(J x.val)^2 ≤ d*(e (O x).1 + e (O x).2) := by
    obtain ⟨hl,hr⟩ := M.interiorFaceOwnersInternal_endpoints x
    have hm := fun T : M.cells.toFinset => List.mem_toFinset.mp T.property
    have ha : M.AreAdjacentCells (O x).1.val (O x).2.val :=
      ⟨hm _,hm _,Or.inl (hl.trans hr.symm)⟩
    have hb : M.AreAdjacentCells (O x).2.val (O x).1.val :=
      ⟨hm _,hm _,Or.inr (hl.trans hr.symm)⟩
    rw [← add_mul]
    simpa only [J,dite_eq_left x.property] using
      oneDimFEFaceJump_pairWeight_le_derivativeEnergy_internal p M u x (cell (O x).1) (cell (O x).2) hl hr ρ hρ (hcomp _ _ ha) (hcomp _ _ hb)
  have hfaces :
      (∑ T : M.cells.toFinset, ∑ y : M.cellInteriorFaceCoordinates (cell T), w T.val*(J y.val)^2) ≤
      d*(2*∑ T, e T) := by
    calc
      _ = _ := M.sum_cell_faces_eq_pair_internal (fun T y => w T*(J y)^2)
      _ ≤ ∑ x, d*(e (O x).1+e (O x).2) := Finset.sum_le_sum fun x _ => hp x
      _ = d*∑ x, (e (O x).1+e (O x).2) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (M.sum_owner_energies_le_internal e he) hd
  have hvol := Finset.sum_le_sum (s := (Finset.univ : Finset ↥M.cells.toFinset))
    (fun T _ => oneDimFECellLaplacian_sq_le_derivativeEnergy_internal p M u (cell T))
  rw [← Finset.mul_sum] at hvol
  rw [Finset.sum_add_distrib]
  exact (add_le_add hvol hfaces).trans_eq (by dsimp only [e,d]; ring)

end SpaceTimeOptimality.Optimality
