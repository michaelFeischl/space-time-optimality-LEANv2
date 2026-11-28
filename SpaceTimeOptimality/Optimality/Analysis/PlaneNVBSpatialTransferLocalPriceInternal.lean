module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferFineFieldInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalApproximationInputsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal

/-! The local gradient errors of the actual fine solution integrate to
at most the full physical spatial price on each candidate forest. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

theorem planeNVBSpatialTransfer_gradientPrice_internal :
    let u : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)) :=
      (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1
    IntegrableOn (fun t => S.localGradientErrorSqInternal p (u t)) (K.slab s) ∧
      (∫ t in K.slab s,S.localGradientErrorSqInternal p (u t))≤
        (planeNVBSearchCellForestPriceInternal I M j p x hx f K s S : ℝ) := by
  intro u
  let g := planeNVBSearchCellFineGradientInternal I M j p x hx f
  let N := fun l => S.val.leafNodes.get l
  let D := fun n => planeNVBSearchCellErrorOperatorInternal (a.nodeTriangle n) (a.searchCellMeasure_le_domain_internal n)
    ((a.nodeTriangle n).searchGradientProjectorInternal p.val)
  let d := fun l (t : ℝ) => ‖D (N l) (g t)‖^2
  have hμ : volume.restrict (K.slab s)≤volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T K s]
    exact heatTimeSlabMeasure_le_global_internal T K s
  have hg (l) : Integrable (d l) (volume.restrict (K.slab s)) :=
    ((D (N l)).comp_memLp' ((Lp.memLp g).mono_measure hμ)).integrable_norm_pow (p:=2) (by decide)
  have he : (fun t => ∑ l,d l t)=ᵐ[volume.restrict (K.slab s)] fun t => S.localGradientErrorSqInternal p (u t) := by
    filter_upwards [(planeNVBSpatialTransfer_selectedGradient_global_internal I M j p x hx f).filter_mono (ae_mono hμ)] with t ht
    apply Finset.sum_congr rfl
    intro l _
    change ‖D (N l) (g t)‖^2=‖D (N l) (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (u t))‖^2
    exact congrArg (fun z => ‖D (N l) z‖^2) ht
  refine ⟨(integrable_finsetSum Finset.univ (fun l _ => hg l)).congr he,?_⟩
  rw [← integral_congr_ae he,show (∫ t in K.slab s,∑ l,d l t)=_ from integral_finsetSum Finset.univ (fun l _ => hg l)]
  unfold planeNVBSearchCellForestPriceInternal
  rw [NNReal.coe_sum]
  apply Finset.sum_le_sum
  intro l _
  let n := N l
  let B := a.nodeTriangle n
  let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
  have hn : 0≤volume.real B.triangle.closedInterior*
      (∫ t in K.slab s,‖R (f t)-B.searchValueProjectorInternal p.val (R (f t))‖^2) :=
    mul_nonneg B.area_pos_internal.le (integral_nonneg fun _ => sq_nonneg _)
  exact (le_add_of_nonneg_right hn).trans_eq (planeNVBSearchCellPrice_eq_internal I M j p x hx f K s n).symm

end SpaceTimeOptimality.Optimality
