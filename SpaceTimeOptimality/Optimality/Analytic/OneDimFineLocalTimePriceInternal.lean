module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFinePriceMomentsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauModelEstimatorInternal

/-! Comparison of the computed local time score with the actual temporal
indicator on the same fine slab. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "V" => SpatialH10 n₁ Ω
local notation "Z" => SpatialVectorL2 n₁ Ω
local notation "μT" => volume.restrict (Ioo 0 T.val)

private theorem fine_gradient_best (F : OneDimSpaceTimeMesh domain roots T)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k) (i : Fin F.time.slabCount)
    (d : Lp Z 2 (volume.restrict (F.time.slab i)))
    (hd : OneDimTrialSlabGradientDefectInternal domain roots T F p k u i d) :
    let a := F.time.cut i.castSucc
    let b := F.time.cut i.succ
    let uI := ((Lp.memLp u.val.val).mono_measure (heatTimeSlabMeasure_le_global_internal T F.time i)).toLp u.val.val
    let G := (oneDimGradientCLM_internal domain).compLp uI
    ‖G-heatHilbertSlabPolynomialProjection_internal (k.val-1) a b (F.time.cut_strictMono i.castSucc_lt_succ) G‖^2 ≤ ‖d‖^2 := by
  intro a b uI G
  let L := oneDimGradientCLM_internal domain
  let f := oneDimRadauTrialContinuousRepresentative domain roots T F p k u
  let g : C(F.time.slab i,Z) := ⟨fun t => L (f ⟨t.val,oneDimSlab_mem_global_internal F i t⟩),
    L.continuous.comp (f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))⟩
  let R := F.time.rightRadauInterpolation i (k.val-2) Z g
  let q := R.property.choose
  have hdeg : ∀ m, k.val-1<m → q.val.coeff m=0 := by
    have hk := k.property
    intro m hm
    exact q.property m (by omega)
  let c := fun l : Fin (k.val-1+1) => q.val.coeff l.val
  let z := heatHilbertSlabPolynomialEvalLp_internal (k.val-1) a b c
  have hq : heatTemporalPolynomial_ofCoeffs (k.val-1) c=q.val := heatLoadPolynomial_ofCoeffs_eq_internal q.val _ hdeg
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=Z) (k.val-1) a b (F.time.cut_strictMono i.castSucc_lt_succ)
  have hbest : ‖G-S.starProjection G‖≤‖G-z‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,S.toSubmodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem (show z∈S from ⟨c,rfl⟩)
  apply (pow_le_pow_left₀ (norm_nonneg _) hbest 2).trans_eq
  have hμ := heatTimeSlabMeasure_le_global_internal T F.time i
  have hoc : volume.restrict (Ioo a b)=volume.restrict (F.time.slab i) := restrict_Ioo_eq_restrict_Ioc
  have hrep := (oneDimRadauTrialContinuousRepresentative_iff domain roots T F p k u f).mp rfl
  have hz := (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs (k.val-1) c) a b).coeFn_toLp
  change ∀ᵐ t ∂volume.restrict (F.time.slab i), ∀ ht : t∈F.time.slab i, d t=g ⟨t,ht⟩-R.val ⟨t,ht⟩ at hd
  have he : (fun t => (G-z) t) =ᵐ[volume.restrict (Ioo a b)] fun t => d t := by
    filter_upwards [Lp.coeFn_sub G z,L.coeFn_compLp uI,((Lp.memLp u.val.val).mono_measure hμ).coeFn_toLp,
      hrep.filter_mono (ae_mono hμ),hz,hd.filter_mono (ae_mono hoc.le),
      ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=b))] with t hsub hG hval hrep' hz' hd' ht
    have hs : t∈F.time.slab i := ⟨ht.1,ht.2.le⟩
    have htrial := hrep' (oneDimSlab_mem_global_internal F i ⟨t,hs⟩)
    have hR := R.property.choose_spec ⟨t,hs⟩
    change z t=PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs (k.val-1) c) at hz'
    rw [hq] at hz'
    exact hsub.trans (congrArg₂ Sub.sub ((hG.trans (congrArg L hval)).trans (congrArg L htrial.symm))
      (hz'.trans hR.symm) |>.trans (hd' hs).symm)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq d,L2.inner_def,L2.inner_def]
  apply Eq.trans _ (congrArg (fun μ : Measure ℝ => ∫ t, inner ℝ (d t) (d t) ∂μ) hoc)
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- The local time score of the fine solution is bounded with coefficient
one by its recomputed temporal indicator. Both use the same load derivative. -/
theorem oneDimPracticalTimeNode_fineSlab_le_indicator_internal (F : Mesh)
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₁ Ω T P.time f)
    (x : SpatialL2 n₁ Ω) (i : Fin F.val.time.slabCount) :
    let u := oneDimRadauSolution domain roots T p k Cg Cr P hP F f x
    (oneDimPracticalTimeNodeInternal hC u.val.val f hf (F.val.time.cut i.castSucc,F.val.time.cut i.succ)).2 ≤
      oneDimRadauModelTimeIndicatorSqInternal domain roots T p k Cg Cr P hP F f x hf i := by
  letI := spatialH10DualRieszInnerInternal n₁ Ω
  letI : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
  intro u
  let Q := F.val.time
  let a := Q.cut i.castSucc
  let b := Q.cut i.succ
  have hnode : (a,b)∈C := hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨_,_,_,idx,ha,hb⟩ := hC.node_endpoint_bounds_internal a b hnode
  obtain ⟨d,g,hd,hg,hη⟩ := (oneDimRadauTemporalIndicatorSq_existsUnique_internal domain roots T p k Cg Cr P hP F f x
    ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots T P f).mpr hf) i).choose_spec.1
  have hp := (oneDimPracticalTimeNodeInternal_spec hC u.val.val f hf (a,b) hnode idx ha hb).2 g hg
  apply NNReal.coe_le_coe.mp
  change (oneDimPracticalTimeNodeInternal hC u.val.val f hf (a,b)).2.val≤_
  apply hp.le.trans
  exact (add_le_add (fine_gradient_best p k F.val u i d hd) le_rfl).trans_eq hη.symm

end SpaceTimeOptimality.Optimality
