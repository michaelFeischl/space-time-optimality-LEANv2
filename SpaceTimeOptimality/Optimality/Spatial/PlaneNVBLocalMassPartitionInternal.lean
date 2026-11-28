module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CoverageInternal
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The global spatial L² mass on the polygon is the sum of the actual
unweighted triangle masses. This converts weighted local estimates to
diameter-dependent global ones. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.localMassPartition_internal {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (v : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
    (∑ l : Fin M.val.leafNodes.length,‖M.cellL2RestrictionInternal (M.val.leafNodes.get l) (List.get_mem _ l) v‖^2)=‖v‖^2 := by
  let B := fun l => a.nodeTriangle (M.val.leafNodes.get l)
  let C := fun l => (B l).triangle.closedInterior
  let U := fun l => interior (C l)
  let g : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := v
  let φ := fun y => ‖g y‖^2
  have hc (l) : U l=ᵐ[volume] C l := by
    have hconv : Convex ℝ (C l) := by
      unfold C
      rw [← Affine.Simplex.convexHull_eq_closedInterior]
      exact convex_convexHull _ _
    exact interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume)
  have sub (l) : U l⊆Ω := (M.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ l)).2
  have cov : (⋃ l,U l)=ᵐ[volume] (Ω : Set NVBPlane) := by
    filter_upwards [ae_all_iff.mpr hc] with y hy
    constructor
    · exact fun hy => iUnion_subset sub hy
    · intro hΩ
      have hyc := M.val.leafNodes_closed_cells_cover.symm ▸ subset_closure hΩ
      obtain ⟨n,hn,hm⟩ := mem_iUnion₂.mp hyc
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hn
      exact mem_iUnion.mpr ⟨l,(hy l).mpr hm⟩
  have hd : Pairwise (fun i l => Disjoint (U i) (U l)) := by
    intro i l hne
    apply Set.disjoint_left.mpr
    intro y hi hl
    exact hne (M.cell_containers_eq_internal (C i∩C l)
      ⟨y,by rw [interior_inter]; exact ⟨hi,hl⟩⟩ i l inter_subset_left inter_subset_right)
  have hi : IntegrableOn φ (Ω : Set NVBPlane) volume := (Lp.memLp g).integrable_norm_pow (p:=2) (by decide)
  have he (l) : ‖M.cellL2RestrictionInternal (M.val.leafNodes.get l) (List.get_mem _ l) v‖^2=∫ y in U l,φ y := by
    rw [setIntegral_congr_set (hc l),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [M.cellL2Restriction_ae_internal (M.val.leafNodes.get l) (List.get_mem _ l) v] with y hy
    change inner ℝ _ _=‖g y‖^2
    rw [hy,real_inner_self_eq_norm_sq]
  simp_rw [he]
  rw [← integral_iUnion_fintype (s:=U) (fun _ => isOpen_interior.measurableSet) hd (fun l => hi.mono_set (sub l)),setIntegral_congr_set cov]
  change _=‖g‖^2
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)

end SpaceTimeOptimality.Optimality
