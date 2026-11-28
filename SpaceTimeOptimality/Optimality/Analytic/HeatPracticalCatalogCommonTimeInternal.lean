module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectionContinuousLinearMapInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

private theorem polynomialRange_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {j k : ℕ} (hjk : j≤k) (a b : ℝ) (hab : a<b) :
    heatHilbertSlabPolynomialClosedSubmodule_internal (E:=V) j a b hab≤
      heatHilbertSlabPolynomialClosedSubmodule_internal k a b hab := by
  rintro w ⟨c,rfl⟩
  let q := heatTemporalPolynomial_ofCoeffs j c
  let d := fun i : Fin (k+1) => q.coeff i.val
  have hd : heatTemporalPolynomial_ofCoeffs k d=q := heatLoadPolynomial_ofCoeffs_eq_internal q k (fun n hn => by
    simp only [q,heatTemporalPolynomial_ofCoeffs_coeff,dite_eq_right (show ¬n<j+1 by omega)])
  refine ⟨d,?_⟩
  apply Lp.ext
  filter_upwards [(heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs k d) a b).coeFn_toLp,
    (heatTemporalPolynomial_eval_memLp_internal q a b).coeFn_toLp] with t hp hq
  change heatHilbertSlabPolynomialEvalLp_internal k a b d t=PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k d) at hp
  change heatHilbertSlabPolynomialEvalLp_internal j a b c t=PolynomialModule.eval t q at hq
  exact hp.trans ((congrArg (PolynomialModule.eval t) hd).trans hq.symm)


variable {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F Q : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C D : Finset (ℝ × ℝ)}

/-- Both components on a shared physical node are independent of which actual
catalog supplies that node. No value is defined off either catalog. -/
theorem heatPracticalCatalogNode_eq_across_catalogs_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (hD : TimePartition.IsTimeForestCatalog k P Q D)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (I : ℝ × ℝ) (hI : I ∈ C) (hI' : I ∈ D) :
    heatPracticalCatalogNodeDataInternal hC u f hf ⟨I,hI⟩ =
      heatPracticalCatalogNodeDataInternal hD u f hf ⟨I,hI'⟩ := by
  apply (heatPracticalCatalogNodeData_eq_iff hD u f hf ⟨I,hI'⟩ _).mpr
  exact (heatPracticalCatalogNodeData_eq_iff hC u f hf ⟨I,hI⟩ _).mp rfl


/-- The actual local price pays for the degree-k moment's L²(V) error. -/
theorem heatPracticalCatalogNode_momentError_le_localPrice_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f) (I : {z : ℝ × ℝ // z ∈ C}) :
    let r := heatPracticalCatalogNodeDataInternal hC u f hf I
    (∫ t in Ioo I.val.1 I.val.2,
      ‖u t-PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val r.1)‖^2) ≤
      (r.2 : ℝ) := by
  intro r
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨h0,hab,ht,i,ha,hb⟩ := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
  obtain ⟨d,hd,_⟩ := hf.existsUnique_derivative_on_subinterval n Ω T P f i ha hab hb
  let μ := volume.restrict (Ioo I.val.1 I.val.2)
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo h0 ht)
  let U := ((Lp.memLp u).mono_measure hμ).toLp u
  let L := heatSpatialGradientCLM_internal n Ω
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := SpatialH10 n Ω)
    k.val I.val.1 I.val.2 hab
  let low := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10 n Ω)
    (k.val-1) I.val.1 I.val.2 hab U
  let B := heatHilbertSlabPolynomialEvalLp_internal k.val I.val.1 I.val.2 r.1
  have hr := (heatPracticalCatalogNodeData_eq_iff hC u f hf I _).mp rfl
  have he : S.starProjection U = B := by
    apply S.eq_starProjection_of_mem_of_inner_eq_zero (show B ∈ S from ⟨r.1,rfl⟩)
    rintro _ ⟨c,rfl⟩
    exact hr.1 c
  have hbest : ‖U-B‖ ≤ ‖U-low‖ := by
    rw [← he,← dist_eq_norm,← dist_eq_norm,S.toSubmodule.dist_starProjection_eq_infDist]
    apply Metric.infDist_le_dist_of_mem
    exact polynomialRange_mono (Nat.sub_le k.val 1) I.val.1 I.val.2 hab
      ((heatHilbertSlabPolynomialClosedSubmodule_internal _ _ _ hab).starProjection_apply_mem U)
  have hL (z : SpatialH10 n Ω) : ‖L z‖ = ‖z‖ := by
    change ‖spatialH10GradientLinear n Ω z‖ = ‖z‖
    rw [spatialH10GradientLinear_apply,spatialH10_norm_eq_gradientNorm]
    rfl
  have hgrad : ‖L.compLp (U-low)‖ = ‖U-low‖ := by
    apply le_antisymm (Lp.norm_le_norm_of_ae_le _) (Lp.norm_le_norm_of_ae_le _)
    all_goals
      filter_upwards [L.coeFn_compLp (U-low)] with t h
      rw [h,hL]
  have hprice := hr.2 d hd
  rw [heatHilbertSlabPolynomialProjection_compLp_internal] at hprice
  have hn : (∫ t in Ioo I.val.1 I.val.2,
      ‖u t-PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val r.1)‖^2) = ‖U-B‖^2 := by
    rw [← heatLoadSlab_norm_sq_integral_internal I.val.1 I.val.2 (U-B)]
    apply integral_congr_ae
    have hB : ⇑B =ᵐ[μ] fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val r.1) :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_sub U B,hB,((Lp.memLp u).mono_measure hμ).coeFn_toLp] with t hs hb' hu
    exact congrArg (fun v : SpatialH10 n Ω => ‖v‖^2)
      ((congrArg₂ (·-·) hu.symm hb'.symm).trans hs.symm)
  rw [hn]
  change (r.2 : ℝ) = ‖(L.compLpL 2 μ) U-(L.compLpL 2 μ) low‖^2+_ at hprice
  rw [← map_sub] at hprice
  change (r.2 : ℝ) = ‖L.compLp (U-low)‖^2+_ at hprice
  rw [hprice,hgrad]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbest 2).trans
    (le_add_of_nonneg_right (heatSlabDataOscillationInternal_nonneg ..))


/-- The source common-time interface step with a genuine shorter predecessor
in its own supplying catalog; its residual estimate is derived internally. -/
theorem heatPracticalCatalogNode_commonInterface_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (hD : TimePartition.IsTimeForestCatalog k P Q D)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (a d t b : ℝ) (had : a ≤ d)
    (hL : (a,t) ∈ C) (hR : (t,b) ∈ C)
    (hS : (d,t) ∈ D) (hR' : (t,b) ∈ D)
    (Cg : {c : ℝ // 1 ≤ c}) (hgrade : b-t ≤ Cg.val*(t-d)) :
    let coarse := heatPracticalCatalogNodeDataInternal hC u f hf ⟨(a,t),hL⟩
    let right := heatPracticalCatalogNodeDataInternal hC u f hf ⟨(t,b),hR⟩
    let short := heatPracticalCatalogNodeDataInternal hD u f hf ⟨(d,t),hS⟩
    let right' := heatPracticalCatalogNodeDataInternal hD u f hf ⟨(t,b),hR'⟩
    let B := fun r : (Fin (k.val+1) → SpatialH10 n Ω) × NNReal =>
      heatTemporalPolynomial_ofCoeffs k.val r.1
    min (t-a) (b-t) * ‖PolynomialModule.eval t (B coarse)-PolynomialModule.eval t (B right)‖^2 ≤
      2*Cg.val*(((k.val : ℝ)+1)^2*(coarse.2 : ℝ) +
        min (t-d) (b-t)*‖PolynomialModule.eval t (B short)-PolynomialModule.eval t (B right')‖^2) := by
  intro coarse right short right' B
  have same : right' = right :=
    heatPracticalCatalogNode_eq_across_catalogs_internal hD hC u f hf (t,b) hR' hR
  obtain ⟨h0,hdt,hT,_⟩ := hD.node_endpoint_bounds_internal d t hS
  obtain ⟨h0',hat,_,_⟩ := hC.node_endpoint_bounds_internal a t hL
  let μ := volume.restrict (Ioc d t)
  have hμ : μ ≤ volume.restrict (Ioo 0 T.val) :=
    restrict_Ioo_eq_restrict_Ioc.symm.le.trans
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo h0 hT))
  let U := ((Lp.memLp u).mono_measure hμ).toLp u
  have hco := heatPracticalCatalogNode_isMomentOn_internal hC u f hf ⟨(a,t),hL⟩
  have hs : IsHeatTimeMomentOnInternal d t hdt k.val U (B short) :=
    heatPracticalCatalogNode_isMomentOn_internal hD u f hf ⟨(d,t),hS⟩
  let q := B coarse
  let Z := heatPolynomialModule_evalLp_Ioc_internal d t hdt q
  have hlocal : ‖U-Z‖^2 ≤ (coarse.2 : ℝ) := by
    let e := fun s : ℝ => ‖u s-PolynomialModule.eval s q‖^2
    have he : ‖U-Z‖^2 = ∫ s in Ioo d t,e s := by
      rw [← integral_Ioc_eq_integral_Ioo,← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub U Z,((Lp.memLp u).mono_measure hμ).coeFn_toLp,
        (heatPolynomialModule_eval_memLp_Ioc_internal q d t hdt).coeFn_toLp] with s h1 h2 h3
      rw [real_inner_self_eq_norm_sq,h1]
      exact congrArg (fun y : SpatialH10 n Ω => ‖y‖^2) (congrArg₂ (·-·) h2 h3)
    have Ufull := (Lp.memLp u).mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo h0' hT))
    have hi := (Ufull.sub (heatTemporalPolynomial_eval_memLp_internal q a t)).integrable_norm_pow
      (by decide : 2 ≠ 0)
    rw [he]
    exact (setIntegral_mono_set (f := e) hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (fun _ => (Ioo_subset_Ioo had (le_refl t) ·)))).trans
      (heatPracticalCatalogNode_momentError_le_localPrice_internal hC u f hf ⟨(a,t),hL⟩)
  have hj := heatTimeMomentOn_coarseInterface_le_internal had hdt
    (hC.node_left_lt_right_internal (t,b) hR) Cg.property hgrade k.val
    U (B short) q hs hco.1 (PolynomialModule.eval t (B right))
  rw [same]
  exact hj.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hlocal (sq_nonneg _)) le_rfl)
    (mul_nonneg (by norm_num) (le_trans zero_le_one Cg.property)))


end SpaceTimeOptimality.Optimality
