module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineLeafGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPriceInternal

/-! On a fine slab where a search address was not split, its full price
consists exactly of the area-weighted scalar load oscillation. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBSearchCellPrice_eq_data_of_noninternal_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : PlaneNVBNode r)
    (h : ¬PlaneNVBTree.isInternalAt ((M i).val.refinement n.root) n.path) :
    let B := a.nodeTriangle n
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
    (planeNVBSearchCellPriceInternal I M j p x hx f I i n : ℝ)=
      volume.real B.triangle.closedInterior*
        (∫ t,‖R (f t)-B.searchValueProjectorInternal p.val (R (f t))‖^2 ∂volume.restrict (I.slab i)) := by
  intro B R
  rw [planeNVBSearchCellPrice_eq_internal]
  suffices hzero : (∫ t,
      ‖planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
        (planeNVBSearchCellFineGradientInternal I M j p x hx f t)-
        B.searchGradientProjectorInternal p.val
          (planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
            (planeNVBSearchCellFineGradientInternal I M j p x hx f t))‖^2 ∂volume.restrict (I.slab i))=0 by
    rw [hzero,zero_add]
  apply integral_eq_zero_of_ae
  filter_upwards [planeNVBSearchCellFineGradient_projected_of_noninternal_internal I M j p x hx f i n h] with t ht
  let v : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior) :=
    planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
      (planeNVBSearchCellFineGradientInternal I M j p x hx f t)
  change ‖v-B.searchGradientProjectorInternal p.val v‖^2=0
  have hv : B.searchGradientProjectorInternal p.val v=v := ht
  rw [hv,sub_self,norm_zero]
  norm_num

end SpaceTimeOptimality.Optimality
