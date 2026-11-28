module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellTimeEnergy
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal

/-! Physical local Binev price e_I(T) of an arbitrary planar forest node and
a physical time slab, using the original load and the selected fine solve. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBSearchCellTimeEnergy_eq_internal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : {t : ℝ // 0<t}} (K : TimePartition T) (s : Fin K.slabCount) (L : E →L[ℝ] F)
    (g : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    (planeNVBSearchCellTimeEnergyInternal K s L g : ℝ)=∫ t,‖L (g t)‖^2 ∂volume.restrict (K.slab s) := by
  have hμ : volume.restrict (K.slab s) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T K s]
    exact heatTimeSlabMeasure_le_global_internal T K s
  let hm := (Lp.memLp g).mono_measure hμ
  let v := hm.toLp g
  change ‖L.compLp v‖^2=_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp v,hm.coeFn_toLp] with t h hv
  change inner ℝ (L.compLp v t) (L.compLp v t)=_
  rw [h,show v t=g t from hv,real_inner_self_eq_norm_sq]

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (n : PlaneNVBNode r)

noncomputable def planeNVBSearchCellPriceInternal : NNReal :=
  let B := a.nodeTriangle n
  let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
  let G := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
  let D := (ContinuousLinearMap.id ℝ _ - B.searchGradientProjectorInternal p.val).comp G
  let V := (ContinuousLinearMap.id ℝ _ - B.searchValueProjectorInternal p.val).comp R
  let u := planeNVBSearchCellFineGradientInternal I M j p x hx f
  planeNVBSearchCellTimeEnergyInternal K s D u+
    ⟨volume.real B.triangle.closedInterior,B.area_pos_internal.le⟩*planeNVBSearchCellTimeEnergyInternal K s V f

theorem planeNVBSearchCellPrice_eq_internal :
    let B := a.nodeTriangle n
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
    let G := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
    let g := planeNVBSearchCellFineGradientInternal I M j p x hx f
    (planeNVBSearchCellPriceInternal I M j p x hx f K s n : ℝ)=
      (∫ t, ‖G (g t)-B.searchGradientProjectorInternal p.val (G (g t))‖^2 ∂volume.restrict (K.slab s))+
      volume.real B.triangle.closedInterior*(∫ t,‖R (f t)-B.searchValueProjectorInternal p.val (R (f t))‖^2 ∂volume.restrict (K.slab s)) := by
  intro B R G g
  let D := (ContinuousLinearMap.id ℝ _ - B.searchGradientProjectorInternal p.val).comp G
  let V := (ContinuousLinearMap.id ℝ _ - B.searchValueProjectorInternal p.val).comp R
  change (planeNVBSearchCellTimeEnergyInternal K s D g : ℝ)+
    volume.real B.triangle.closedInterior*(planeNVBSearchCellTimeEnergyInternal K s V f : ℝ)=_
  rw [planeNVBSearchCellTimeEnergy_eq_internal K s D g,planeNVBSearchCellTimeEnergy_eq_internal K s V f]
  rfl

end SpaceTimeOptimality.Optimality
