module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectionContinuousLinearMapInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingFunctionalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlabProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlabPropertiesInternal

/-! From the actual H-valued Galerkin load to the two dual-valued projected
loads in the homogeneous lifting argument. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The H-valued projection selected by the model solver represents precisely the
full dual temporal projection after the physical Gelfand pivot. -/
theorem heatTemporalProjectLoadOnSlab_pivot_internal
    (n : {j : ℕ // 0<j}) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : {t : ℝ // 0<t}) (P : TimePartition T) (k : ℕ)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) (i : Fin P.slabCount) :
    letI := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let J := spatialGelfandPivotCLMInternal n Ω
    let g := heatRestrictLoadToSlab n Ω T P f i
    let H := heatTemporalProjectLoadOnSlab n Ω T P k f i
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    heatHilbertSlabPolynomialProjection_internal k a b (P.cut_strictMono i.castSucc_lt_succ) (J.compLp g) =
      J.compLp (H.evalLp a b) := by
  let : InnerProductSpace ℝ (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  let : CompleteSpace (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  let := spatialH10DualRieszInnerInternal n Ω
  let : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  intro J g H a b
  have hab : a<b := P.cut_strictMono i.castSucc_lt_succ
  have h := heatTemporalProjectLoadOnSlab_evalLp_eq_projection_internal n Ω T P k f i
  have hH : heatHilbertSlabPolynomialProjection_internal k a b hab g = H.evalLp a b := h.symm
  exact (heatHilbertSlabPolynomialProjection_compLp_internal J k a b hab g).trans (congrArg (fun z => J.compLp z) hH)

/-- On the full dual projector the continuous representative is the image of the
physical solver polynomial. Testing this representative at any real coordinate
(in particular any physical Radau node) is precisely the solver's H pairing. -/
theorem heatTemporalProjectLoadOnSlab_dual_test_internal
    (n : {j : ℕ // 0<j}) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : {t : ℝ // 0<t}) (P : TimePartition T) (k : ℕ)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) (i : Fin P.slabCount) :
    letI := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let J := spatialGelfandPivotCLMInternal n Ω
    let H := heatTemporalProjectLoadOnSlab n Ω T P k f i
    let W := PolynomialModule.map ℝ J.toLinearMap H.val
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let g := heatRestrictLoadToSlab n Ω T P f i
    let d := heatHilbertSlabPolynomialProjection_internal k a b (P.cut_strictMono i.castSucc_lt_succ) (J.compLp g)
    (∀ m, k<m → W.coeff m = 0) ∧
      (⇑d =ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t W) ∧
      ∀ (t : ℝ) (z : SpatialH10 n Ω), (show SpatialH10 n Ω →L[ℝ] ℝ from PolynomialModule.eval t W) z =
        inner ℝ (PolynomialModule.eval t H.val) z.value.val := by
  let : InnerProductSpace ℝ (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  let := spatialH10DualRieszInnerInternal n Ω
  let : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  intro J H W a b g d
  have h (t : ℝ) : PolynomialModule.eval t W = J (PolynomialModule.eval t H.val) :=
    PolynomialModule.eval_map ℝ J.toLinearMap H.val t
  refine ⟨?_,?_,?_⟩
  · intro m hm
    change J (H.val.coeff m) = 0
    rw [H.property m hm,map_zero]
  · have hd : d = J.compLp (H.evalLp a b) := heatTemporalProjectLoadOnSlab_pivot_internal n Ω T P k f i
    rw [hd]
    have hH : ⇑(H.evalLp a b) =ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t H.val := MemLp.coeFn_toLp _
    filter_upwards [J.coeFn_compLp (H.evalLp a b),hH] with t ht he
    exact ht.trans ((congrArg J he).trans (h t).symm)
  · intro t z
    exact (congrArg (fun w : SpatialH10Dual n Ω => (show SpatialH10 n Ω →L[ℝ] ℝ from w) z) (h t)).trans
      (spatialGelfandPivotCLMInternal_apply_apply n Ω _ z)

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
  (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q)
  (U : OneDimSpaceTimeMesh domain roots T) (hU : Q.Reachable k U)

/-- On an actual pair of nested slabs the projected increment for the common
shifted dual data equals the pivot of the increment formed with the original
H-valued solver projections. The given global load is the model's actual f. -/
theorem oneDimFirstSlabLifting_projectedPhysicalLoad_increment_internal
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (j : Fin Q.time.slabCount) (l : Fin U.time.slabCount) (hs : U.time.slab l ⊆ Q.time.slab j) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {m : ℕ // 0<m} := ⟨1,Nat.zero_lt_one⟩
    letI := spatialH10DualRieszInnerInternal n domain.openDomain
    letI : CompleteSpace (SpatialH10Dual n domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono l.castSucc_lt_succ)).mp hs
    let R := heatSubintervalL2RestrictInternal (E := SpatialH10Dual n domain.openDomain) ends.2 ends.1
    let J := spatialGelfandPivotCLMInternal n domain.openDomain
    let gc := J.compLp (heatRestrictLoadToSlab n domain.openDomain T Q.time f j)
    let gf := J.compLp (heatRestrictLoadToSlab n domain.openDomain T U.time f l)
    let Hc := (heatTemporalProjectLoadOnSlab n domain.openDomain T Q.time k.val f j).evalLp (Q.time.cut j.castSucc) (Q.time.cut j.succ)
    let Hf := (heatTemporalProjectLoadOnSlab n domain.openDomain T U.time k.val f l).evalLp (U.time.cut l.castSucc) (U.time.cut l.succ)
    let Pc := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10Dual n domain.openDomain) k.val _ _ (Q.time.cut_strictMono j.castSucc_lt_succ)
    let Pf := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10Dual n domain.openDomain) k.val _ _ (U.time.cut_strictMono l.castSucc_lt_succ)
    let Wc := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ j
    let Wf := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ U (hQ.trans hU) l
    Pf (gf-Wf) - R (Pc (gc-Wc)) = J.compLp Hf - R (J.compLp Hc) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let := spatialH10DualRieszInnerInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro n ends R J gc gf Hc Hf Pc Pf Wc Wf
  let h := heatRestrictLoadToSlab n domain.openDomain T Q.time f j
  let g := heatRestrictLoadToSlab n domain.openDomain T U.time f l
  have hR : R gc = gf := by
    apply Lp.ext
    have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ends.2 ends.1))
    filter_upwards [heatSubintervalL2RestrictInternal_ae ends.2 ends.1 gc,(J.coeFn_compLp h).filter_mono hμ,
      J.coeFn_compLp g,(heatRestrictLoadToSlab_ae n domain.openDomain T Q.time f j).filter_mono hμ,
      heatRestrictLoadToSlab_ae n domain.openDomain T U.time f l] with t hR hJ hJ' hc hf
    exact hR.trans (hJ.trans ((congrArg J (hc.trans hf.symm)).trans hJ'.symm))
  have hdelta := oneDimFirstSlabLiftingFunctional_projected_increment_internal P p k u₀ h₀ Q hQ U hU j l hs gc
  change Pf (R gc-Wf) - R (Pc (gc-Wc)) = Pf (R gc)-R (Pc gc) at hdelta
  have hfine : Pf gf = J.compLp Hf := heatTemporalProjectLoadOnSlab_pivot_internal n domain.openDomain T U.time k.val f l
  have hcoarse : Pc gc = J.compLp Hc := heatTemporalProjectLoadOnSlab_pivot_internal n domain.openDomain T Q.time k.val f j
  rw [hR,hfine,hcoarse] at hdelta
  exact hdelta

end SpaceTimeOptimality.Optimality
