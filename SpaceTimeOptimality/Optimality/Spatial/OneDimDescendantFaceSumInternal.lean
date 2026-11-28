module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimDescendantFaceInjectionInternal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite charge of inherited interval faces to the faces of a single parent. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}

/-- Each old face is charged at most once over the selected subcells.
The fine contribution vanishes on new faces. -/
theorem OneDimForestMesh.sum_descendant_face_le_internal
    (P U : OneDimForestMesh domain roots) (T : {v : SpatialInterval // v ∈ P.cells})
    (D : Finset SpatialInterval) (hU : ∀ J : D, J.val ∈ U.cells)
    (hT : ∀ J : D, J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell)
    (g : (J : D) → (U.cellInteriorFaceCoordinates ⟨J.val,hU J⟩) → ℝ)
    (G : (P.cellInteriorFaceCoordinates T) → ℝ)
    (hnew : ∀ J x, x.val ∉ P.interiorFaceCoordinates → g J x = 0)
    (hold : ∀ J x (hx : x.val ∈ P.interiorFaceCoordinates),
      g J x ≤ G ⟨x.val,(oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots P T _).mpr
        ⟨hx,oldFace_iff_endpoint_of_contained_internal P U T ⟨_,hU J⟩ (hT J) x.property hx⟩⟩)
    (hpos : ∀ x, 0 ≤ G x) :
    (∑ J : D, ∑ x, g J x) ≤ ∑ x, G x := by
  classical
  let Z := Σ J : D, {x : ℝ // x ∈ U.cellInteriorFaceCoordinates ⟨J.val,hU J⟩}
  let s : Finset Z := Finset.univ.filter fun z => z.2.val ∈ P.interiorFaceCoordinates
  let E := P.descendantInheritedFaceEmbedding_internal U T
  let coord : Z → ℝ := fun z => z.2.val
  let F : ℝ → ℝ := fun x => if hx : x ∈ P.cellInteriorFaceCoordinates T then G ⟨x,hx⟩ else 0
  have memOld (z : Z) (hz : z ∈ s) : z.2.val ∈ P.interiorFaceCoordinates :=
    (Finset.mem_filter.mp hz).2
  let input (z : Z) (hz : z ∈ s) :
      (Σ J : {v : SpatialInterval // v ∈ U.cells ∧ v.oneDimClosedCell ⊆ T.val.oneDimClosedCell},
        {x : ℝ // x ∈ U.cellInteriorFaceCoordinates ⟨J.val,J.property.1⟩ ∧ x ∈ P.interiorFaceCoordinates}) :=
    ⟨⟨z.1.val,hU z.1,hT z.1⟩,⟨z.2.val,z.2.property,memOld z hz⟩⟩
  have coordEq (z : Z) (hz : z ∈ s) : (E (input z hz)).val = coord z :=
    P.descendantInheritedFaceEmbedding_internal_val U T _
  have hinj : Set.InjOn coord (s : Set Z) := by
    rintro ⟨J,x⟩ hz ⟨K,y⟩ hw h
    have he := E.injective (Subtype.ext ((coordEq _ hz).trans (h.trans (coordEq _ hw).symm)))
    have hJK : J = K := Subtype.ext (congrArg (fun e => e.1.val) he)
    subst K
    exact congrArg (Sigma.mk J) (Subtype.ext h)
  have htarget : s.image coord ⊆ P.cellInteriorFaceCoordinates T := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact coordEq z hz ▸ (E (input z hz)).property
  have hsum : (∑ z ∈ s, g z.1 z.2) ≤ ∑ x ∈ P.cellInteriorFaceCoordinates T, F x := by
    refine Finset.sum_le_sum_of_injOn coord hinj htarget ?_ ?_
    · intro z hz
      have hmem := htarget (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
      simpa only [F,dite_eq_left hmem] using hold z.1 z.2 (memOld z hz)
    · intro x hx _
      simpa only [F,dite_eq_left hx] using hpos ⟨x,hx⟩
  calc
    (∑ J : D, ∑ x, g J x) = ∑ z : Z, g z.1 z.2 := (Fintype.sum_sigma (fun z : Z => g z.1 z.2)).symm
    _ = ∑ z ∈ s, g z.1 z.2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      exact hnew z.1 z.2 (fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    _ ≤ ∑ x ∈ P.cellInteriorFaceCoordinates T, F x := hsum
    _ = ∑ x, G x := by
      rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun x _ => dite_eq_left x.property

end SpaceTimeOptimality.Optimality
