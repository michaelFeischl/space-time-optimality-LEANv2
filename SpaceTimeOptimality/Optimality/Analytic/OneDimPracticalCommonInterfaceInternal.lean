module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalTimeMomentErrorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalMomentCatalogInternal

/-! Actual coarse-interface prices from independently generated
catalogs in the time-meet comparison. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F Q : TimePartition T} {k : {q : ℕ // 2≤q}} {C C' : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The short predecessor may be visible only in the supplying
catalog. Its right neighbor belongs to both catalogs and therefore has
the same true moment in both computations. -/
theorem oneDimPracticalTimePrice_commonInterface_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C) (hY : TimePartition.IsTimeForestCatalog k P Q C')
    (u : Lp V 2 μT) (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT)
    (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)
    (a d t b : ℝ) (had : a≤d) (hI : (a,t)∈C) (hJ : (t,b)∈C)
    (hS : (d,t)∈C') (hJ' : (t,b)∈C') (Cg : ℝ) (hCg : 1≤Cg) (hg : b-t≤Cg*(t-d)) :
    (oneDimPracticalInterfacePriceInternal hC u f hf (a,t) (t,b):ℝ)≤
      2*Cg*(((k.val:ℝ)+1)^2*((oneDimPracticalTimeNodeInternal hC u f hf (a,t)).2:ℝ)+
      (oneDimPracticalInterfacePriceInternal hY u f hf (d,t) (t,b):ℝ)) := by
  let pc := fun I => heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC u f hf I).1
  let py := fun I => heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hY u f hf I).1
  have same : py (t,b)=pc (t,b) := by
    dsimp only [pc,py]
    rw [oneDimPracticalTimeNode_eq_across_catalogs_internal hY f hf u hC (t,b) hJ' hJ]
  obtain ⟨h0,hdt,hT,_⟩ := hY.node_endpoint_bounds_internal d t hS
  obtain ⟨h0',hat,_,_⟩ := hC.node_endpoint_bounds_internal a t hI
  let μ := volume.restrict (Ioc d t)
  have hμ : μ≤μT := restrict_Ioo_eq_restrict_Ioc.symm.le.trans (Measure.restrict_mono_set volume (Ioo_subset_Ioo h0 hT))
  let U := ((Lp.memLp u).mono_measure hμ).toLp u
  have hco := oneDimPracticalTimeNode_isMomentOn_internal hC u f hf a t hI
  have hs : IsHeatTimeMomentOnInternal d t hdt k.val U (py (d,t)) := oneDimPracticalTimeNode_isMomentOn_internal hY u f hf d t hS
  let q := pc (a,t)
  let Z := heatPolynomialModule_evalLp_Ioc_internal d t hdt q
  have hlocal : ‖U-Z‖^2≤((oneDimPracticalTimeNodeInternal hC u f hf (a,t)).2:ℝ) := by
    let e := fun s : ℝ => ‖u s-PolynomialModule.eval s q‖^2
    have he : ‖U-Z‖^2=∫ s in Ioo d t,e s := by
      rw [← integral_Ioc_eq_integral_Ioo,← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub U Z,((Lp.memLp u).mono_measure hμ).coeFn_toLp,
        (heatPolynomialModule_eval_memLp_Ioc_internal q d t hdt).coeFn_toLp] with s h1 h2 h3
      rw [real_inner_self_eq_norm_sq,h1]
      exact congrArg (fun y : V => ‖y‖^2) (congrArg₂ (·-·) h2 h3)
    have Ufull := (Lp.memLp u).mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo h0' hT))
    have hi := (Ufull.sub (heatTemporalPolynomial_eval_memLp_internal q a t)).integrable_norm_pow (by decide : 2≠0)
    rw [he]
    exact (setIntegral_mono_set (f:=e) hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (fun _ => (Ioo_subset_Ioo had (le_refl t) ·)))).trans
      (oneDimPracticalTimeMoment_error_le_localPrice_internal hC u f hf a t hI)
  have hj := heatTimeMomentOn_coarseInterface_le_internal had hdt (hC.node_left_lt_right_internal (t,b) hJ) hCg hg k.val
    U (py (d,t)) q hs hco.1 (PolynomialModule.eval t (pc (t,b)))
  rw [oneDimPracticalInterfacePriceInternal_eq hC u f hf a t b hI hJ,
    oneDimPracticalInterfacePriceInternal_eq hY u f hf d t b hS hJ']
  change _≤2*Cg*(_+min (t-d) (b-t)*‖PolynomialModule.eval t (py (d,t))-PolynomialModule.eval t (py (t,b))‖^2)
  rw [same]
  exact hj.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlocal (sq_nonneg _)) le_rfl) (by linarith))

end SpaceTimeOptimality.Optimality
