module

public import SpaceTimeOptimality.Optimality.Analytic.HeatActualSolutionResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogNodeDataCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionMapInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionSuccessorOscillationInternal

/-! Actual local dual derivative defect controlled by the practical catalog price and physical error. -/
public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality


private theorem mapLp_norm_sq
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (a b : ℝ) (L : E →L[ℝ] G) (hL : ∀ z, ‖L z‖ = ‖z‖)
    (z : Lp E 2 (volume.restrict (Ioo a b))) : ‖L.compLp z‖^2 = ‖z‖^2 := by
  rw [← heatLoadSlab_norm_sq_integral_internal a b (L.compLp z),
    ← heatLoadSlab_norm_sq_integral_internal a b z]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp z] with t ht
  rw [ht,hL]

private theorem complement_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (z : Lp E 2 (volume.restrict (Ioo a b))) :
    ‖z-heatHilbertSlabPolynomialProjection_internal j a b hab z‖ ≤ ‖z‖ := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  change ‖z-S.starProjection z‖ ≤ ‖z‖
  rw [← dist_eq_norm,S.toSubmodule.dist_starProjection_eq_infDist]
  simpa only [dist_zero_right] using
    (Metric.infDist_le_dist_of_mem (x := z) (S.zero_mem : (0 : Lp E 2 (volume.restrict (Ioo a b))) ∈ S))

private theorem projected_equation_bound
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (PE : E →L[ℝ] E) (PG : G →L[ℝ] G) (A : E →L[ℝ] G)
    (hE : ∀ z, ‖z-PE z‖ ≤ ‖z‖) (hG : ∀ z, ‖z-PG z‖ ≤ ‖z‖)
    (hA : ∀ z, ‖A z‖^2 = ‖z‖^2) (hcomm : ∀ z, PG (A z) = A (PE z))
    (u v : E) (du dv f : G) (he : du+A u=f) (osc : ℝ)
    (hf : ‖f-PG f‖^2 ≤ osc) :
    ‖dv-PG dv‖^2 ≤ 4*(‖dv-du‖^2+‖v-u‖^2+‖v-PE v‖^2+osc) := by
  let B := ContinuousLinearMap.id ℝ E-PE
  let D := ContinuousLinearMap.id ℝ G-PG
  have hc z : D (A z)=A (B z) := by
    change A z-PG (A z)=A (z-PE z)
    rw [hcomm,map_sub]
  have hid : D dv=(D (dv-du)+D f-A (B v))+A (B (v-u)) := by
    rw [← he]
    simp only [map_add,map_sub,hc]
    abel
  have ht : ‖D dv‖ ≤ ‖D (dv-du)‖+‖D f‖+‖A (B v)‖+‖A (B (v-u))‖ := by
    rw [hid]
    linarith only [norm_add_le (D (dv-du)) (D f),
      norm_sub_le (D (dv-du)+D f) (A (B v)),
      norm_add_le (D (dv-du)+D f-A (B v)) (A (B (v-u)))]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hfour : ‖D dv‖^2 ≤
      4*(‖D (dv-du)‖^2+‖D f‖^2+‖A (B v)‖^2+‖A (B (v-u))‖^2) := by
    nlinarith only [hsq,sq_nonneg (‖D (dv-du)‖-‖D f‖),
      sq_nonneg (‖D (dv-du)‖-‖A (B v)‖),sq_nonneg (‖D (dv-du)‖-‖A (B (v-u))‖),
      sq_nonneg (‖D f‖-‖A (B v)‖),sq_nonneg (‖D f‖-‖A (B (v-u))‖),
      sq_nonneg (‖A (B v)‖-‖A (B (v-u))‖)]
  rw [hA,hA] at hfour
  have hd : ‖D (dv-du)‖^2 ≤ ‖dv-du‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hG (dv-du)) 2
  have hv : ‖B (v-u)‖^2 ≤ ‖v-u‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hE (v-u)) 2
  change ‖D f‖^2 ≤ osc at hf
  change ‖D dv‖^2 ≤ 4*(‖dv-du‖^2+‖v-u‖^2+‖B v‖^2+osc)
  linarith only [hfour,hd,hv,hf]

theorem heatPracticalCatalogNode_derivativeDefect_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (x : SpatialH10 n Ω)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (w : HeatAmbientXFTCIntersection n Ω T) (I : {q : ℝ × ℝ // q ∈ C}) :
    letI := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let hi := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
    let hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1)
    let u := heatActualSolutionInternal n Ω T x f
    let v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.1
    let y : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
    let dv : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.2.val.2
    let dy : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
    let vI := ((Lp.memLp v).mono_measure hμ).toLp v
    let yI := ((Lp.memLp y).mono_measure hμ).toLp y
    let dvI := ((Lp.memLp dv).mono_measure hμ).toLp dv
    let dyI := ((Lp.memLp dy).mono_measure hμ).toLp dy
    ‖dvI-heatHilbertSlabPolynomialProjection_internal (k.val-1) I.val.1 I.val.2 hi.2.1 dvI‖^2 ≤
      4*(‖dvI-dyI‖^2+‖vI-yI‖^2+
        ((heatPracticalCatalogNodeDataInternal hC v f hf I).2 : ℝ)) := by

  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  intro hi hμ u v y dv dy vI yI dvI dyI
  let a := I.val.1
  let b := I.val.2
  have hab : a < b := hi.2.1
  let j := k.val-1
  let A := heatVariationalLaplacianInternal n Ω
  let J := spatialGelfandPivotCLMInternal n Ω
  let G := heatSpatialGradientCLM_internal n Ω
  let fH := ((Lp.memLp f).mono_measure hμ).toLp f
  let fD := J.compLp fH
  let PV := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10 n Ω) j a b hab
  let PD := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10Dual n Ω) j a b hab
  let PG := heatHilbertSlabPolynomialProjection_internal (E := SpatialVectorL2 n Ω) j a b hab
  let AL := A.compLpL 2 (volume.restrict (Ioo a b))
  obtain ⟨h0,hab',hT,idx,ha,hb⟩ := hi
  obtain ⟨d,hd,_⟩ := hf.existsUnique_derivative_on_subinterval n Ω T P f idx ha hab' hb
  have hfD : ⇑fD =ᵐ[volume.restrict (Ioo a b)] fun t => J (f t) := by
    filter_upwards [J.coeFn_compLp fH,((Lp.memLp f).mono_measure hμ).coeFn_toLp] with t h1 h2
    exact h1.trans (congrArg J h2)
  have hfd : HasSlabLoadDerivativeInternal (fun t => fD t) a b d := by
    obtain ⟨H,hc,he,hinc⟩ := hd
    exact ⟨H,hc,he.trans hfD.symm,hinc⟩
  let osc := heatSlabDataOscillationInternal (k.val-2) a b hab d
  have hosc : ‖fD-PD fD‖^2 ≤ osc := by
    have hk : k.val-2+1=k.val-1 := by omega
    simpa only [hk] using
      heatLoadProjection_successor_sq_le_oscillation_internal (k.val-2) a b hab fD d hfd
  have heq : dyI+AL yI=fD := by
    apply Lp.ext
    have hpde := (heatActualSolution_residual_ae_internal n Ω T x f).filter_mono (ae_mono hμ)
    filter_upwards [Lp.coeFn_add dyI (AL yI),A.coeFn_compLp yI,hfD,
      ((Lp.memLp y).mono_measure hμ).coeFn_toLp,
      ((Lp.memLp dy).mono_measure hμ).coeFn_toLp,hpde] with t hs hA hf' hy hdy hp
    change (dyI+AL yI) t=dyI t+(AL yI) t at hs
    change (AL yI) t=A (yI t) at hA
    change yI t=y t at hy
    change dyI t=dy t at hdy
    rw [hs,hA,hy,hdy,hf']
    exact hp.1
  have hAn (z : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo a b))) :
      ‖AL z‖^2=‖z‖^2 :=
    mapLp_norm_sq a b A (heatVariationalLaplacian_norm_eq_internal n Ω) z
  have hAc (z : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo a b))) :
      PD (AL z)=AL (PV z) :=
    (heatHilbertSlabPolynomialProjection_mapCLM_internal j a b hab z A).symm
  have hGn (z : SpatialH10 n Ω) : ‖G z‖=‖z‖ := by
    change ‖spatialH10GradientLinear n Ω z‖=‖z‖
    rw [spatialH10GradientLinear_apply,spatialH10_norm_eq_gradientNorm]
    rfl
  have hGdiff : G.compLp vI-PG (G.compLp vI)=G.compLp (vI-PV vI) := by
    rw [← heatHilbertSlabPolynomialProjection_mapCLM_internal j a b hab vI G]
    exact (map_sub (G.compLpₗ 2 (volume.restrict (Ioo a b))) vI (PV vI)).symm
  have hprice := ((heatPracticalCatalogNodeData_eq_iff hC v f hf I _).mp rfl).2 d hd
  change ((heatPracticalCatalogNodeDataInternal hC v f hf I).2 : ℝ)=
    ‖G.compLp vI-PG (G.compLp vI)‖^2+osc at hprice
  rw [hGdiff,mapLp_norm_sq a b G hGn] at hprice
  rw [hprice]
  have h := projected_equation_bound
    (E := Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo a b)))
    (G := Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo a b)))
    PV PD AL (complement_norm_le j a b hab)
    (complement_norm_le j a b hab) hAn hAc yI vI dyI dvI fD heq osc hosc
  change ‖dvI-PD dvI‖^2 ≤ 4*(‖dvI-dyI‖^2+‖vI-yI‖^2+(‖vI-PV vI‖^2+osc))
  calc
    _ ≤ 4*(‖dvI-dyI‖^2+‖vI-yI‖^2+‖vI-PV vI‖^2+osc) := h
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
