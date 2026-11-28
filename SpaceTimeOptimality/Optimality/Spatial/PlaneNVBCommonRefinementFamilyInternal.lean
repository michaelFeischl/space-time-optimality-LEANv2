module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayCellCountInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEInternal

/-! One common physical refinement for every slab space in a finite family. -/
public section
open TopologicalSpace
namespace SpaceTimeOptimality.Optimality

theorem planeNVB_commonRefinement_exists_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {n : ℕ} (hn : 0 < n) (M : Fin n → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
          ∃ i, PlaneNVBTree.isInternalAt ((M i).val.refinement z.root) z.path) ∧
      R.val.cells.toFinset.card ≤ ∑ i, (M i).val.cells.toFinset.card ∧
      ∀ (p : {q : ℕ // 1 ≤ q}) i,
        planeNVBConformingFESubmoduleInternal p (M i) ≤
          planeNVBConformingFESubmoduleInternal p R := by
  classical
  have finite_overlay : ∀ m : ℕ,
      ∀ A : Fin (m+1) → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
        (∀ z : PlaneNVBNode r,
          PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
            ∃ i, PlaneNVBTree.isInternalAt ((A i).val.refinement z.root) z.path) ∧
        R.val.cells.toFinset.card ≤ ∑ i, (A i).val.cells.toFinset.card := by
    intro m
    induction m with
    | zero =>
      intro A
      refine ⟨A 0,?_,?_⟩
      · intro z
        constructor
        · exact fun h => ⟨0,h⟩
        · rintro ⟨i,hi⟩
          simpa only [Fin.fin_one_eq_zero i] using hi
      · exact le_of_eq (Fin.sum_univ_one (fun i : Fin 1 => (A i).val.cells.toFinset.card)).symm
    | succ m ih =>
      intro A
      obtain ⟨R,hR,hcount⟩ := ih (fun i => A i.castSucc)
      refine ⟨R.overlay (A (Fin.last (m+1))),?_,?_⟩
      · intro z
        rw [(PlaneNVBMeshV2.overlay_characterization R (A (Fin.last (m+1))) _).mp rfl z]
        constructor
        · rintro (hr | hl)
          · obtain ⟨i,hi⟩ := (hR z).mp hr
            exact ⟨i.castSucc,hi⟩
          · exact ⟨Fin.last (m+1),hl⟩
        · rintro ⟨i,hi⟩
          by_cases hlast : i=Fin.last (m+1)
          · subst i
            exact Or.inr hi
          · have hik : i.val < m+1 := by
              have := i.isLt
              have hne : i.val ≠ m+1 := fun he => hlast (Fin.ext he)
              omega
            exact Or.inl ((hR z).mpr ⟨⟨i.val,hik⟩,hi⟩)
      · calc
          _ ≤ R.val.cells.toFinset.card + (A (Fin.last (m+1))).val.cells.toFinset.card :=
            (R.overlay_card_bounds_internal (A (Fin.last (m+1)))).2.2
          _ ≤ (∑ i : Fin (m+1), (A i.castSucc).val.cells.toFinset.card) +
              (A (Fin.last (m+1))).val.cells.toFinset.card := Nat.add_le_add_right hcount _
          _ = ∑ i, (A i).val.cells.toFinset.card := (Fin.sum_univ_castSucc (fun i : Fin (m+2) => (A i).val.cells.toFinset.card)).symm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨R,hR,hcount⟩ := finite_overlay m M
  refine ⟨R,hR,hcount,?_⟩
  intro p i
  apply heatCellwiseFESubmodule_mono_of_cell_cover_internal
  intro j
  obtain ⟨B,hB,hsub⟩ := planeNVB_cell_cover_of_history_inclusion_internal (M i) R
    (fun z hz => (hR z).mpr ⟨i,hz⟩) _ (List.get_mem R.val.cells j)
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hB
  exact ⟨b,hsub⟩

end SpaceTimeOptimality.Optimality
