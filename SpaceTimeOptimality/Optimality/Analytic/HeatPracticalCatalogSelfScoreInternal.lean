module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogMomentInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialTemporalEstimatorInternal

/-! The exact catalog temporal self-score of the actual selected planar solution. -/
public section
open Set MeasureTheory TopologicalSpace Polynomial
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

private theorem lp_norm_eq_of_measure_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure ℝ} (hμ : μ = ν) (u : Lp E 2 μ) (v : Lp E 2 ν)
    (h : (u : ℝ → E) =ᵐ[μ] v) : ‖u‖ = ‖v‖ := by
  subst ν
  exact congrArg norm (Lp.ext h)

private theorem polynomial_projection_residual_le_radau
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (P : PolynomialModule ℝ E) (hP : ∀ m, j+2 < m → P.coeff m = 0)
    (u : Lp E 2 (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))))
    (hu : (u : ℝ → E) =ᵐ[volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))]
      fun t => PolynomialModule.eval t P) :
    ‖u-heatHilbertSlabPolynomialProjection_internal (j+1) _ _
      (I.cut_strictMono i.castSucc_lt_succ) u‖^2 ≤
      ‖I.radauPolynomialDefectLpInternal i j P‖^2 := by
  classical
  let W := heatRadauNodalPolynomialInternal (I.rightRadauNode i j)
  let D := W • PolynomialModule.single ℝ 0 (P.coeff (j+2))
  let R := P-D
  have hdeg : W.natDegree = j+2 := heatRadauNodalPolynomialInternal_natDegree _
  have htop : W.coeff (j+2) = 1 := hdeg ▸
    (heatRadauNodalPolynomialInternal_monic (I.rightRadauNode i j)).coeff_natDegree
  have hR (m : ℕ) (hm : j+1 < m) : R.coeff m = 0 := by
    change P.coeff m-(W • PolynomialModule.single ℝ 0 (P.coeff (j+2))).coeff m = 0
    simp only [PolynomialModule.smul_single_apply,Nat.zero_le,↓reduceIte,Nat.sub_zero]
    by_cases he : m=j+2
    · subst m
      rw [htop,one_smul,sub_self]
    · have hgt : j+2 < m := by omega
      rw [hP m hgt,coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),zero_smul,sub_self]
  let c : Fin (j+1+1) → E := fun m => R.coeff m
  have hc : heatTemporalPolynomial_ofCoeffs (j+1) c = R := by
    apply PolynomialModule.ext
    ext m
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hm : m < j+1+1
    · simp only [dite_eq_left hm,c]
    · rw [dite_eq_right hm,hR m (by omega)]
  let r := heatHilbertSlabPolynomialEvalLp_internal (j+1) (I.cut i.castSucc) (I.cut i.succ) c
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) (j+1)
    (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
  have hr : r ∈ S := by
    exact ⟨c,rfl⟩
  have hmin : ‖u-S.starProjection u‖ ≤ ‖u-r‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,S.toSubmodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem hr
  have hμ : volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ)) =
      volume.restrict (I.slab i) := restrict_Ioo_eq_restrict_Ioc
  have hd : (I.radauPolynomialDefectLpInternal i j P : ℝ → E) =ᵐ[
      volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))]
      fun t => PolynomialModule.eval t D := by
    rw [hμ]
    filter_upwards [I.radauPolynomialDefectLpInternal_ae i j P hP,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t he ht
    have hpoint := I.radauDefect_pointwise_internal i j P hP ⟨t,ht⟩
    have hev : PolynomialModule.eval t D = W.eval t • P.coeff (j+2) := by
      simp only [D,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul]
    exact (he ht).trans (hpoint.trans hev.symm)
  have hn : ‖u-r‖ = ‖I.radauPolynomialDefectLpInternal i j P‖ := by
    apply lp_norm_eq_of_measure_eq hμ
    filter_upwards [Lp.coeFn_sub u r,hu,
      (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs (j+1) c)
        (I.cut i.castSucc) (I.cut i.succ)).coeFn_toLp,hd] with t hs hu' hr' hd'
    change r t = PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs (j+1) c) at hr'
    change (u-r) t = u t-r t at hs
    rw [hs,hu',hr',hc,hd']
    simp only [R,map_sub,sub_sub_cancel]
  exact (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans_eq (congrArg (·^2) hn)

private theorem catalog_polynomial_eq_of_ae
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f) (I : {q : ℝ × ℝ // q ∈ C})
    (R : PolynomialModule ℝ (SpatialH10 n Ω)) (hR : ∀ m, k.val < m → R.coeff m=0)
    (hu : (u : ℝ → SpatialH10 n Ω) =ᵐ[volume.restrict (Ioc I.val.1 I.val.2)]
      fun t => PolynomialModule.eval t R) :
    heatTemporalPolynomial_ofCoeffs k.val
      (heatPracticalCatalogNodeDataInternal hC u f hf I).1 = R := by
  let hi := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
  let hμ : volume.restrict (Ioc I.val.1 I.val.2) ≤ volume.restrict (Ioo 0 T.val) :=
    restrict_Ioo_eq_restrict_Ioc.symm.le.trans
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1))
  let uI := ((Lp.memLp u).mono_measure hμ).toLp u
  have he : uI = heatPolynomialModule_evalLp_Ioc_internal I.val.1 I.val.2 hi.2.1 R := by
    apply Lp.ext
    filter_upwards [((Lp.memLp u).mono_measure hμ).coeFn_toLp,hu,
      (heatPolynomialModule_eval_memLp_Ioc_internal R I.val.1 I.val.2 hi.2.1).coeFn_toLp]
      with t hr hv hp
    exact hr.trans (hv.trans hp.symm)
  have hm : IsHeatTimeMomentOnInternal I.val.1 I.val.2 hi.2.1 k.val uI R := by
    refine ⟨hR,?_⟩
    intro V hV
    rw [he,sub_self,inner_zero_left]
  exact (heatTimeMomentOn_existsUnique_internal I.val.1 I.val.2 hi.2.1 k.val uI).unique
    (heatPracticalCatalogNode_isMomentOn_internal hC u f hf I) hm

/-- On its own partition, the canonical field's catalog moments reproduce every
slab polynomial and its whole practical temporal score is bounded with coefficient
one by its actual squared temporal indicators, for the same original load. -/
theorem heatPracticalCatalogPath_selected_selfScore_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P F : TimePartition T)
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q})
    (hQ : P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P F C)
    (hnode : ∀ i : Fin Q.time.slabCount,
      (Q.time.cut i.castSucc,Q.time.cut i.succ) ∈ C)
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f) :
    let k : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
    let poly := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
    let trial : Q.trialStageInternal p k :=
      ⟨poly,Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let u := (Q.trialStageAmbientInternal p k trial).2.val.1
    let node := fun i : Fin Q.time.slabCount =>
      (⟨(Q.time.cut i.castSucc,Q.time.cut i.succ),hnode i⟩ : {q : ℝ × ℝ // q ∈ C})
    let data := fun i => heatPracticalCatalogNodeDataInternal hC u f hf (node i)
    let value := fun (i : Fin Q.time.slabCount) (t : ℝ) =>
      ∑ q : Fin (k.val+1), t^q.val • (data i).1 q
    let duration : Fin Q.time.slabCount → NNReal := fun i =>
      ⟨Q.time.cut i.succ-Q.time.cut i.castSucc,
        sub_nonneg.mpr (Q.time.cut_strictMono i.castSucc_lt_succ).le⟩
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let score : NNReal := duration first * ‖x-value first 0‖₊^2 +
      (∑ i : Fin Q.time.slabCount, (data i).2) +
      ∑ i : Fin Q.time.slabCount,
        if hi : i.val+1 < Q.time.slabCount then
          let next : Fin Q.time.slabCount := ⟨i.val+1,hi⟩
          min (duration i) (duration next) *
            ‖value i (Q.time.cut i.succ)-value next (Q.time.cut i.succ)‖₊^2
        else 0
    let η := (planeNVB_solvedTemporalIndicators_existsUnique_internal
      P Q.time j hQ Q.spatial p x hx f hf).choose.2
    (∀ i t, value i t = PolynomialModule.eval t (poly i)) ∧
      (score : ℝ) ≤ ∑ i : Fin Q.time.slabCount, (η i : ℝ) := by
  classical
  intro k poly trial u node data value duration first score η
  let solve := planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f
  have hsol : HeatPhysicalProjectedTimeEquationInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω Q.time j
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)) x f poly := solve.choose_spec.1
  have hm := (Q.mem_trialStageInternal_iff p k poly).mp trial.property
  have hpoly (i : Fin Q.time.slabCount) :
      heatTemporalPolynomial_ofCoeffs k.val (data i).1 = poly i := by
    exact catalog_polynomial_eq_of_ae hC u f hf (node i) (poly i) (hm.1 i)
      (Q.trialStageAmbient_value_slab_internal p k trial i)
  have hvalue (i : Fin Q.time.slabCount) (t : ℝ) :
      value i t = PolynomialModule.eval t (poly i) := by
    change (∑ q : Fin (k.val+1),t^q.val • (data i).1 q) = _
    rw [← heatTemporalPolynomial_ofCoeffs_eval,hpoly i]
  refine ⟨hvalue,?_⟩
  have hη : ∀ i, IsHeatPhysicalTemporalIndicatorSqInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
      Q.time j i (poly i) f (η i) := by
    let solved := planeNVB_solvedTemporalIndicators_existsUnique_internal
      P Q.time j hQ Q.spatial p x hx f hf
    have he : solved.choose.1 = poly := solve.choose_spec.2 _ solved.choose_spec.1.1
    simpa only [he] using solved.choose_spec.1.2
  have hlocal (i : Fin Q.time.slabCount) : ((data i).2 : ℝ) ≤ (η i : ℝ) := by
    let := spatialH10DualRieszInnerInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let : CompleteSpace (SpatialH10Dual ⟨2,Nat.zero_lt_succ 1⟩ Ω) := by
      unfold SpatialH10Dual
      infer_instance
    obtain ⟨g,hg,he⟩ := hη i
    let u0 : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)) := u
    let hi := hC.node_endpoint_bounds_internal (node i).val.1 (node i).val.2 (node i).property
    let hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1)
    let uI : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))) :=
      ((Lp.memLp u0).mono_measure hμ).toLp (u0 : ℝ → SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    let L := heatSpatialGradientCLM_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let G := L.compLp uI
    let R := PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (poly i)
    have hR (m : ℕ) (hm' : j+2 < m) : R.coeff m = 0 := by
      change (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) ((poly i).coeff m) = 0
      rw [hm.1 i m hm',map_zero]
    have hu : (u0 : ℝ → SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) =ᵐ[
        volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))]
        fun t => PolynomialModule.eval t (poly i) := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact Q.trialStageAmbient_value_slab_internal p k trial i
    have hG : (G : ℝ → SpatialVectorL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) =ᵐ[
        volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))]
        fun t => PolynomialModule.eval t R := by
      filter_upwards [L.coeFn_compLp uI,((Lp.memLp u0).mono_measure hμ).coeFn_toLp,hu]
        with t hG' hu' hp
      change G t = L (uI t) at hG'
      change uI t = u0 t at hu'
      rw [hG',hu',hp]
      exact (PolynomialModule.eval_map ℝ
        (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (poly i) t).symm
    have hb := polynomial_projection_residual_le_radau Q.time i j R hR G hG
    have hprice := ((heatPracticalCatalogNodeData_eq_iff hC u f hf (node i) _).mp rfl).2 g hg
    have hk1 : k.val-1 = j+1 := by change j+2-1 = j+1; omega
    have hk2 : k.val-2 = j := by change j+2-2 = j; omega
    change ((data i).2 : ℝ) =
      ‖G-heatHilbertSlabPolynomialProjection_internal (k.val-1) _ _ hi.2.1 G‖^2 +
        heatSlabDataOscillationInternal (k.val-2) _ _ hi.2.1 g at hprice
    rw [hk1,hk2] at hprice
    have hsum := add_le_add hb (le_refl
      (heatSlabDataOscillationInternal j (Q.time.cut i.castSucc) (Q.time.cut i.succ)
        (Q.time.cut_strictMono i.castSucc_lt_succ) g))
    exact (hprice.trans_le hsum).trans_eq he.symm
  obtain ⟨w,hw,hslab⟩ := hsol
  have hfirst : value first 0 = x := by
    rw [hvalue]
    have hstart : Q.time.cut first.castSucc = 0 := Q.time.cut_zero
    have ht := (hslab first).1.2.1
    rw [hstart] at ht
    exact ht.trans hw
  have hjump (i : Fin Q.time.slabCount) (hi : i.val+1 < Q.time.slabCount) :
      value i (Q.time.cut i.succ) = value ⟨i.val+1,hi⟩ (Q.time.cut i.succ) := by
    rw [hvalue,hvalue]
    have hij : i.succ = (⟨i.val+1,hi⟩ : Fin Q.time.slabCount).castSucc := Fin.ext rfl
    have ht := hm.2.2.2 i ⟨i.val+1,hi⟩ hij
    simpa only [← hij] using ht
  have hinterfaces : (∑ i : Fin Q.time.slabCount,
      if hi : i.val+1 < Q.time.slabCount then
        let next : Fin Q.time.slabCount := ⟨i.val+1,hi⟩
        min (duration i) (duration next) *
          ‖value i (Q.time.cut i.succ)-value next (Q.time.cut i.succ)‖₊^2
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hi
      simp only [hjump i hi,sub_self,nnNorm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    · rfl
  have hscore : score = ∑ i : Fin Q.time.slabCount, (data i).2 := by
    dsimp only [score]
    rw [hfirst,hinterfaces]
    simp only [sub_self,nnNorm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,add_zero]
  rw [hscore,NNReal.coe_sum]
  exact Finset.sum_le_sum (fun i _ => hlocal i)

end SpaceTimeOptimality.Optimality
