module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningCatalogInvariantInternal
import Mathlib.Tactic

/-! Every common-coarsening time slab is a literal node of the actual fine equal-section catalog. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- A reachable node whose two endpoints are final F cuts was visited in
the actual F catalog, even when its own Q history was independent. -/
theorem IsTimeForestCatalog.reachable_node_of_shared_cuts_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C)
    (Q : TimePartition tEnd) (hQ : P₀.IsEqualMSectionRefinement k Q)
    (q : Fin Q.slabCount)
    (hleft : Q.cut q.castSucc ∈ Set.range F.cut)
    (hright : Q.cut q.succ ∈ Set.range F.cut) :
    (Q.cut q.castSucc,Q.cut q.succ) ∈ C := by
  rcases h.reachable_node_in_catalog_or_leaf_internal Q hQ q with hmem | ⟨f,hsub⟩
  · exact hmem
  have hends := (Set.Ioc_subset_Ioc_iff
    (Q.cut_strictMono q.castSucc_lt_succ)).mp hsub
  have hQrightMem : Q.cut q.succ ∈ F.slab f :=
    hsub ⟨Q.cut_strictMono q.castSucc_lt_succ, le_refl _⟩
  obtain ⟨r,hr⟩ := hright
  have hrEq := F.cut_eq_slab_right_of_mem_internal r f (hr ▸ hQrightMem)
  have hRight : Q.cut q.succ = F.cut f.succ := by
    rw [hrEq] at hr
    exact hr.symm
  have hLeftLe : Q.cut q.castSucc ≤ F.cut f.castSucc := by
    apply cut_le_slab_left_of_lt_right_internal F f _ hleft
    rw [← hRight]
    exact Q.cut_strictMono q.castSucc_lt_succ
  have hLeft : Q.cut q.castSucc = F.cut f.castSucc :=
    le_antisymm hLeftLe hends.2
  rw [hLeft,hRight]
  exact h.roots_leaves_subset.2
    (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩)

/-- The exact common-cut partition's every leaf is an actual node of the
F catalog, not merely an abstract equal-section interval. -/
theorem IsTimeForestCatalog.commonCutPartition_leaves_mem_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C)
    (Q : TimePartition tEnd) (hQ : P₀.IsEqualMSectionRefinement k Q) :
    ∀ c : Fin (commonCutPartitionInternal Q F).slabCount,
      ((commonCutPartitionInternal Q F).cut c.castSucc,
        (commonCutPartitionInternal Q F).cut c.succ) ∈ C := by
  let D := commonCutPartitionInternal Q F
  have hF : P₀.IsEqualMSectionRefinement k F :=
    h.selected_tiling_isEqualMSectionRefinement_internal F
      (fun f => h.roots_leaves_subset.2
        (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩))
  have hLam := independent_equalMSection_leaves_laminar_internal k P₀ Q F hQ hF
  intro c
  rcases common_cut_leaf_supplier_of_laminar_internal Q F D
      (commonCutPartitionInternal_cuts Q F) hLam c with ⟨q,hEq⟩ | ⟨f,hEq⟩
  · have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (D.cut_strictMono c.castSucc_lt_succ))).mp hEq
    have hleftF : D.cut c.castSucc ∈ Set.range F.cut := by
      have hDc : D.cut c.castSucc ∈ (List.ofFn D.cut).toFinset :=
        List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨c.castSucc,rfl⟩)
      have hFc := (commonCutPartitionInternal_cuts_subset_right Q F) hDc
      obtain ⟨r,hr⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hFc)
      exact ⟨r,hr⟩
    have hrightF : D.cut c.succ ∈ Set.range F.cut := by
      have hDc : D.cut c.succ ∈ (List.ofFn D.cut).toFinset :=
        List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨c.succ,rfl⟩)
      have hFc := (commonCutPartitionInternal_cuts_subset_right Q F) hDc
      obtain ⟨r,hr⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hFc)
      exact ⟨r,hr⟩
    have hNode := h.reachable_node_of_shared_cuts_internal Q hQ q
      (he.1 ▸ hleftF) (he.2 ▸ hrightF)
    change (D.cut c.castSucc,D.cut c.succ) ∈ C
    rw [he.1,he.2]
    exact hNode
  · have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (D.cut_strictMono c.castSucc_lt_succ))).mp hEq
    change (D.cut c.castSucc,D.cut c.succ) ∈ C
    rw [he.1,he.2]
    exact h.roots_leaves_subset.2
      (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩)

end SpaceTimeOptimality.Optimality.TimePartition
