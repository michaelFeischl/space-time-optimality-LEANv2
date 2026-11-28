module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferLocalPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalApproximationInternal

/-! The planar sp-a bound on every candidate time path, for the actual
selected fine solution and the genuine L² projector of each spatial core. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

private theorem sum_projector_error
    (p : {q : ℕ // 1≤q}) (C L : ℝ) (hC : 0≤C) (hL : 1≤L)
    (hl : ∀ (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
      (Metric.infDist z (planeNVBConformingFESubmoduleInternal p S : Set _))^2≤L*S.localGradientErrorSqInternal p z)
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (S : Fin K.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (hs : ∀ s,(S s).localMassProjectorStableInternal p C)
    (w : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let u : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)) :=
      (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1
    (∑ s,∫ t in K.slab s,‖w t-((S s).massProjectorInternal p (w t)).val‖^2)≤
      2*(1+C)^2*L*(‖w-u‖^2+∑ s,(planeNVBSearchCellForestPriceInternal I M j p x hx f K s (S s) : ℝ)) := by
  intro u
  let A := 2*(1+C)^2*L
  have hA : 0≤A := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  let e := fun t => w t-u t
  let F := fun s => (planeNVBSearchCellForestPriceInternal I M j p x hx f K s (S s) : ℝ)
  have hμ (s) : volume.restrict (K.slab s)≤volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T K s]
    exact heatTimeSlabMeasure_le_global_internal T K s
  have he (s) : ⇑(w-u)=ᵐ[volume.restrict (K.slab s)] e := (Lp.coeFn_sub w u).filter_mono (ae_mono (hμ s))
  have hnorm : (∑ s,∫ t in K.slab s,‖e t‖^2)=‖w-u‖^2 := by
    apply Eq.trans _ (K.sum_slab_energy_of_ae_internal (w-u) (fun _ => e) he)
    exact Finset.sum_congr rfl fun s _ =>
      (intervalIntegral.integral_of_le (f:=fun t => ‖e t‖^2) (K.cut_strictMono s.castSucc_lt_succ).le).symm
  have bound (s) : (∫ t in K.slab s,‖w t-((S s).massProjectorInternal p (w t)).val‖^2)≤
      A*((∫ t in K.slab s,‖e t‖^2)+F s) := by
    let P := (planeNVBConformingFESubmoduleInternal p (S s)).subtypeL.comp ((S s).massProjectorInternal p)
    let D := ContinuousLinearMap.id ℝ _-P
    let G := fun t => (S s).localGradientErrorSqInternal p (u t)
    have hg : IntegrableOn G (K.slab s) ∧ (∫ t in K.slab s,G t)≤F s :=
      planeNVBSpatialTransfer_gradientPrice_internal I M j p x hx f K s (S s)
    have hi : IntegrableOn (fun t => ‖e t‖^2) (K.slab s) :=
      (((Lp.memLp w).sub (Lp.memLp u)).mono_measure (hμ s)).integrable_norm_pow (p:=2) (by decide)
    have hw : IntegrableOn (fun t => ‖D (w t)‖^2) (K.slab s) :=
      (D.comp_memLp' ((Lp.memLp w).mono_measure (hμ s))).integrable_norm_pow (p:=2) (by decide)
    calc
      _ ≤ ∫ t in K.slab s,A*(‖e t‖^2+G t) := integral_mono hw ((hi.add hg.1).const_mul A)
        (fun t => (S s).localMassProjector_sq_le_internal p C L hC hL (hs s) (w t) (u t) (hl (S s) (u t)))
      _ = A*((∫ t in K.slab s,‖e t‖^2)+∫ t in K.slab s,G t) := by rw [integral_const_mul,integral_add hi hg.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hg.2) hA
  calc
    _ ≤ ∑ s,A*((∫ t in K.slab s,‖e t‖^2)+F s) := Finset.sum_le_sum fun s _ => bound s
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,hnorm]

/-- Uniform planar spatial approximation transfer, with the citation and
stability bounds fixed before the fine solve, time tiling, cores and data. -/
theorem planeNVBSpatialTransfer_slabPrice_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (C : ℝ) (hC : 0≤C)
    (hc : PlaneNVBLocalLipschitzStarsInternal a) (hl : PlaneNVBLocalVeeserFamilyInternal a p) :
    ∃ A : ℝ,0<A ∧ ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (j : ℕ)
      (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (K : TimePartition T) (S : Fin K.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a),
      (∀ s,(S s).localMassProjectorStableInternal p C) →
      ∀ w : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)),
      let u : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)) :=
        (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1
      Real.sqrt (∑ s,∫ t in K.slab s,‖w t-((S s).massProjectorInternal p (w t)).val‖^2)≤
        A*(‖w-u‖+Real.sqrt (∑ s,(planeNVBSearchCellForestPriceInternal I M j p x hx f K s (S s) : ℝ))) := by
  obtain ⟨L,hL,h⟩ := planeNVBLocalVeeser_uniform_internal a p hc hl
  let B := 2*(1+C)^2*L
  have hp : 0<B := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (by linarith)
  refine ⟨Real.sqrt B,Real.sqrt_pos.mpr hp,?_⟩
  intro T I M j x hx f K S hs w u
  let F := ∑ s,(planeNVBSearchCellForestPriceInternal I M j p x hx f K s (S s) : ℝ)
  have hF : 0≤F := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hsq := sum_projector_error p C L hC hL h I M j x hx f K S hs w
  have hm : ‖w-u‖^2+F≤(‖w-u‖+Real.sqrt F)^2 := by
    nlinarith only [Real.sq_sqrt hF,mul_nonneg (norm_nonneg (w-u)) (Real.sqrt_nonneg F)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),?_⟩
  rw [mul_pow,Real.sq_sqrt hp.le]
  exact hsq.trans (mul_le_mul_of_nonneg_left hm hp.le)

end SpaceTimeOptimality.Optimality
