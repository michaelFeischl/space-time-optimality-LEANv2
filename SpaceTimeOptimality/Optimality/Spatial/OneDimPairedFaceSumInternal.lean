module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellInteriorFaceIffGlobal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimInteriorFaceOwner
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Reindex the cellwise interval face sum by its two incident leaves. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.OneDimForestMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain roots)

open Classical in
/-- The ordered left and right leaves at the physical interior face. -/
noncomputable def interiorFaceOwnersInternal (x : M.interiorFaceCoordinates) :
    M.cells.toFinset × M.cells.toFinset :=
  let h := (oneDimInteriorFace_owner_existsUnique domain roots M x.val).mp x.property
  (⟨h.choose.1,List.mem_toFinset.mpr h.choose_spec.1.1⟩,
   ⟨h.choose.2,List.mem_toFinset.mpr h.choose_spec.1.2.1⟩)

open Classical in
theorem interiorFaceOwnersInternal_endpoints (x : M.interiorFaceCoordinates) :
    (M.interiorFaceOwnersInternal x).1.val.right = x.val ∧
    (M.interiorFaceOwnersInternal x).2.val.left = x.val :=
  ((oneDimInteriorFace_owner_existsUnique domain roots M x.val).mp x.property).choose_spec.1.2.2

open Classical in
private theorem left_owner (x : M.interiorFaceCoordinates) (T : M.cells.toFinset)
    (he : T.val.right = x.val) : T = (M.interiorFaceOwnersInternal x).1 := by
  let O := M.interiorFaceOwnersInternal x
  let h := (oneDimInteriorFace_owner_existsUnique domain roots M x.val).mp x.property
  have heq := h.choose_spec.2 (T.val,O.2.val)
    ⟨List.mem_toFinset.mp T.property,List.mem_toFinset.mp O.2.property,he,(M.interiorFaceOwnersInternal_endpoints x).2⟩
  exact Subtype.ext (congrArg Prod.fst heq)

open Classical in
private theorem right_owner (x : M.interiorFaceCoordinates) (T : M.cells.toFinset)
    (he : T.val.left = x.val) : T = (M.interiorFaceOwnersInternal x).2 := by
  let O := M.interiorFaceOwnersInternal x
  let h := (oneDimInteriorFace_owner_existsUnique domain roots M x.val).mp x.property
  have heq := h.choose_spec.2 (O.1.val,T.val)
    ⟨List.mem_toFinset.mp O.1.property,List.mem_toFinset.mp T.property,(M.interiorFaceOwnersInternal_endpoints x).1,he⟩
  exact Subtype.ext (congrArg Prod.snd heq)

open Classical in
/-- Summing incident interior faces over all cells gives exactly one left and
one right copy of every global interior face, with the physical cell retained. -/
theorem sum_cell_faces_eq_pair_internal (g : SpatialInterval → ℝ → ℝ) :
    (∑ T : M.cells.toFinset, ∑ y : M.cellInteriorFaceCoordinates ⟨T.val,List.mem_toFinset.mp T.property⟩, g T.val y.val) =
      ∑ x : M.interiorFaceCoordinates,
        (g (M.interiorFaceOwnersInternal x).1.val x.val + g (M.interiorFaceOwnersInternal x).2.val x.val) := by
  classical
  let C := ↥M.cells.toFinset
  let F := ↥M.interiorFaceCoordinates
  let faces (T : C) := M.cellInteriorFaceCoordinates ⟨T.val,List.mem_toFinset.mp T.property⟩
  let Z := Σ T : C, ↥(faces T)
  let L (x : F) : C := (M.interiorFaceOwnersInternal x).1
  let R (x : F) : C := (M.interiorFaceOwnersInternal x).2
  have hl (x : F) := (M.interiorFaceOwnersInternal_endpoints x).1
  have hr (x : F) := (M.interiorFaceOwnersInternal_endpoints x).2
  let left (x : F) : Z := ⟨L x,⟨x.val,(oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots M _ _).mpr
    ⟨x.property,Or.inr (hl x).symm⟩⟩⟩
  let right (x : F) : Z := ⟨R x,⟨x.val,(oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots M _ _).mpr
    ⟨x.property,Or.inl (hr x).symm⟩⟩⟩
  have hne (x y : F) (h : left x = right y) : False := by
    have hxy : x = y := Subtype.ext (congrArg (fun z : Z => z.2.val) h)
    subst y
    have hcell : L x = R x := congrArg Sigma.fst h
    have hright : (L x).val.left = x.val := hcell ▸ hr x
    exact (L x).val.left_lt_right.ne (hright.trans (hl x).symm)
  let f : F ⊕ F → Z := Sum.elim left right
  have hinj : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Z => z.2.val) h))
    · exact (hne x y h).elim
    · exact (hne y x h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : Z => z.2.val) h))
  have hsurj : Function.Surjective f := by
    rintro ⟨T,y⟩
    obtain ⟨hx,hend⟩ := (oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots M _ _).mp y.property
    let x : F := ⟨y.val,hx⟩
    rcases hend with he|he
    · refine ⟨Sum.inr x,?_⟩
      have heq : T = R x := M.right_owner x T he.symm
      apply Sigma.ext heq.symm
      exact (Subtype.heq_iff_coe_eq (fun y => Iff.of_eq (congrArg (fun V : C => y ∈ faces V) heq.symm))).mpr rfl
    · refine ⟨Sum.inl x,?_⟩
      have heq : T = L x := M.left_owner x T he.symm
      apply Sigma.ext heq.symm
      exact (Subtype.heq_iff_coe_eq (fun y => Iff.of_eq (congrArg (fun V : C => y ∈ faces V) heq.symm))).mpr rfl
  let E := Equiv.ofBijective f ⟨hinj,hsurj⟩
  let G := fun z : Z => g z.1.val z.2.val
  calc
    _ = ∑ z : Z, G z := (Fintype.sum_sigma G).symm
    _ = ∑ z : F ⊕ F, G (f z) := (Fintype.sum_equiv E _ G fun _ => rfl).symm
    _ = _ := by rw [Fintype.sum_sum_type,Finset.sum_add_distrib]; rfl

open Classical in
/-- The sum of both incident values over the faces counts any cell at most twice. -/
theorem sum_owner_energies_le_internal (e : M.cells.toFinset → ℝ) (he : ∀ T, 0 ≤ e T) :
    (∑ x : M.interiorFaceCoordinates, (e (M.interiorFaceOwnersInternal x).1 + e (M.interiorFaceOwnersInternal x).2)) ≤
      2 * ∑ T, e T := by
  classical
  have h (f : M.interiorFaceCoordinates → M.cells.toFinset) (hf : Function.Injective f) :
      (∑ x, e (f x)) ≤ ∑ T, e T := by
    apply Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _)
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => he _
  have hl := h (fun x => (M.interiorFaceOwnersInternal x).1) (by
    intro x y hxy
    exact Subtype.ext ((M.interiorFaceOwnersInternal_endpoints x).1.symm.trans
      ((congrArg (fun T : M.cells.toFinset => T.val.right) hxy).trans (M.interiorFaceOwnersInternal_endpoints y).1)))
  have hr := h (fun x => (M.interiorFaceOwnersInternal x).2) (by
    intro x y hxy
    exact Subtype.ext ((M.interiorFaceOwnersInternal_endpoints x).2.symm.trans
      ((congrArg (fun T : M.cells.toFinset => T.val.left) hxy).trans (M.interiorFaceOwnersInternal_endpoints y).2)))
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add hl hr

end SpaceTimeOptimality.Optimality.OneDimForestMesh
