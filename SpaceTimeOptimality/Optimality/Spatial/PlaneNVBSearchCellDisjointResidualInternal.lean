module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! True L² energy of disjoint candidate leaves contained in one fine
triangle, including time integration of an arbitrary fine residual. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) {ι : Type*} [Fintype ι]
    (n : ι ↪ Fin S.val.leafNodes.length) (B : TwoDimNVBTriangle)
    (h : ∀ k,(a.nodeTriangle (S.val.leafNodes.get (n k))).triangle.closedInterior⊆B.triangle.closedInterior)

theorem PlaneNVBMeshV2.searchCell_subregion_energy_le_internal
    (g : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)) :
    (∑ k,‖planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (h k)) ℝ g‖^2)≤‖g‖^2 := by
  let C := fun k => (a.nodeTriangle (S.val.leafNodes.get (n k))).triangle.closedInterior
  let U := fun k => interior (C k)
  let φ := fun x => ‖g x‖^2
  let R := fun k => planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (h k)) ℝ
  have hU (k) : U k=ᵐ[volume] C k := by
    have hc : Convex ℝ (C k) := by
      unfold C
      rw [← Affine.Simplex.convexHull_eq_closedInterior]
      exact convex_convexHull _ _
    exact interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)
  have hd : Pairwise (fun k l => Disjoint (U k) (U l)) := by
    intro k l hne
    apply Set.disjoint_left.mpr
    intro y hy hz
    apply hne
    apply n.injective
    apply S.cell_containers_eq_internal (C k∩C l) _ (n k) (n l) inter_subset_left inter_subset_right
    exact ⟨y,by rw [interior_inter]; exact ⟨hy,hz⟩⟩
  have hi : IntegrableOn φ B.triangle.closedInterior volume := (Lp.memLp g).integrable_norm_pow (p:=2) (by decide)
  have sub (k) : U k⊆B.triangle.closedInterior := interior_subset.trans (h k)
  have he (k) : ‖R k g‖^2=∫ y in U k,φ y := by
    rw [setIntegral_congr_set (hU k),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [planeNVBSearchCellRestrictLp_ae_internal (Measure.restrict_mono_set volume (h k)) g] with y hy
    change inner ℝ (R k g y) (R k g y)=‖g y‖^2
    rw [show R k g y=g y from hy,real_inner_self_eq_norm_sq]
  have hall : ‖g‖^2=∫ y in B.triangle.closedInterior,φ y := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
  change (∑ k,‖R k g‖^2)≤_
  simp_rw [he]
  rw [hall,← integral_iUnion_fintype (s:=U) (fun k => isOpen_interior.measurableSet) hd (fun k => hi.mono_set (sub k))]
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (iUnion_subset sub))

theorem PlaneNVBMeshV2.searchCell_subprism_energy_le_internal {μ : Measure ℝ}
    (w : Lp (Lp ℝ 2 (volume.restrict B.triangle.closedInterior)) 2 μ) :
    (∑ k,∫ t,‖planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (h k)) ℝ (w t)‖^2 ∂μ)≤‖w‖^2 := by
  let R := fun k => planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (h k)) ℝ
  let d := fun k (t : ℝ) => ‖R k (w t)‖^2
  have hi (k) : Integrable (d k) μ := ((R k).comp_memLp' (Lp.memLp w)).integrable_norm_pow (p:=2) (by decide)
  change (∑ k,∫ t,d k t ∂μ)≤‖w‖^2
  rw [← integral_finsetSum (f:=d) Finset.univ (fun k _ => hi k)]
  have hall : ‖w‖^2=∫ t,‖w t‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
  rw [hall]
  exact integral_mono (integrable_finsetSum _ (fun k _ => hi k))
    ((Lp.memLp w).integrable_norm_pow (p:=2) (by decide))
    (fun t => by simpa only [Finset.sum_apply] using S.searchCell_subregion_energy_le_internal n B h (w t))

end SpaceTimeOptimality.Optimality
