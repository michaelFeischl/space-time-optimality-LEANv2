module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalGraphPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferFineFieldInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalTimeSearchDataInternal

/-! The selected coarse and fine physical gradient polynomials on each fine
time slab represent one common global graph-value difference. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem mappedGradient_evalLp_norm_eq_localValue
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (P : TimePartition T) (q : Fin P.slabCount)
    (W : PolynomialModule ℝ (SpatialH10 n Ω))
    (g : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (he : ∀ᵐ t ∂volume.restrict (P.slab q),
      g t = PolynomialModule.eval t W) :
    ‖heatPolynomialModule_evalLp_Ioc_internal _ _
      (P.cut_strictMono q.castSucc_lt_succ)
      (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) W)‖^2 =
      ‖P.overlayOpenRestrictInternal q g‖^2 := by
  let V := SpatialH10 n Ω
  let Z := SpatialVectorL2 n Ω
  let B := PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) W
  let R := heatPolynomialModule_evalLp_Ioc_internal
    (P.cut q.castSucc) (P.cut q.succ) (P.cut_strictMono q.castSucc_lt_succ) B
  let L := P.overlayOpenRestrictInternal q g
  have hR : ‖R‖^2 = ∫ t, ‖R t‖^2 ∂volume.restrict (P.slab q) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    change (∫ t in Ioc (P.cut q.castSucc) (P.cut q.succ), inner ℝ (R t) (R t)) =
      ∫ t in Ioc (P.cut q.castSucc) (P.cut q.succ), ‖R t‖^2
    simp only [real_inner_self_eq_norm_sq]
  have hL : ‖L‖^2 = ∫ t, ‖L t‖^2 ∂volume.restrict (P.slab q) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    change (∫ t in Ioo (P.cut q.castSucc) (P.cut q.succ), inner ℝ (L t) (L t)) =
      ∫ t in Ioc (P.cut q.castSucc) (P.cut q.succ), ‖L t‖^2
    rw [integral_Ioc_eq_integral_Ioo]
    simp only [real_inner_self_eq_norm_sq]
  have hGIoo : ∀ᵐ t ∂volume.restrict (Ioo (P.cut q.castSucc) (P.cut q.succ)),
      L t = g t := by
    exact ((Lp.memLp g).mono_measure (heatTimeSlabMeasure_le_global_internal T P q)).coeFn_toLp
  have hG : ∀ᵐ t ∂volume.restrict (P.slab q), L t = g t := by
    simpa only [heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P q] using hGIoo
  have hmap (t : ℝ) : PolynomialModule.eval t B =
      spatialH10GradientLinear n Ω (PolynomialModule.eval t W) :=
    PolynomialModule.eval_map ℝ (spatialH10GradientLinear n Ω) W t
  have hRL : ∀ᵐ t ∂volume.restrict (P.slab q),
      ‖R t‖^2 = ‖L t‖^2 := by
    filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal B _ _
      (P.cut_strictMono q.castSucc_lt_succ)).coeFn_toLp,
      hG,
      he] with t hB hG hW
    change R t = PolynomialModule.eval t B at hB
    change L t = g t at hG
    rw [hB, hmap, spatialH10GradientLinear_apply,
      ← hW, hG]
    exact congrArg (·^2) (spatialH10_norm_eq_gradientNorm n Ω (g t)).symm
  change ‖R‖^2 = ‖L‖^2
  rw [hR, hL]
  exact integral_congr_ae hRL

theorem planeNVBSelected_temporalGradient_local_norm_eq_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P Q : TimePartition T)
    (M : Fin P.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (N : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {d : ℕ // 1 ≤ d})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hxP : x ∈ planeNVBConformingFESpace p (M ⟨0, P.slabCount_pos⟩))
    (hxQ : x ∈ planeNVBConformingFESpace p (N ⟨0, Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin P.slabCount) (q : Fin Q.slabCount)
    (contained : Q.slab q ⊆ P.slab i) :
    let u := (planeNVB_projectedTime_existsUnique_internal P M j p x hxP f).choose
    let v := (planeNVB_projectedTime_existsUnique_internal Q N j p x hxQ f).choose
    let d := (planeNVBSelectedAmbientXInternal Q N j p x hxQ f).val.1 -
      (planeNVBSelectedAmbientXInternal P M j p x hxP f).val.1
    ‖heatPolynomialModule_evalLp_Ioc_internal _ _
      (Q.cut_strictMono q.castSucc_lt_succ)
      (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2, Nat.zero_lt_succ 1⟩ Ω)
        (v q-u i))‖^2 = ‖Q.overlayOpenRestrictInternal q d‖^2 := by
  intro u v d
  let uP : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)) :=
    (planeNVBSelectedAmbientXInternal P M j p x hxP f).val.1
  let uQ : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)) :=
    (planeNVBSelectedAmbientXInternal Q N j p x hxQ f).val.1
  have hμ : volume.restrict (Q.slab q) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q q]
    exact heatTimeSlabMeasure_le_global_internal T Q q
  have hparent : volume.restrict (Q.slab q) ≤ volume.restrict (P.slab i) :=
    Measure.restrict_mono_set volume contained
  have hq := planeNVBSpatialTransfer_selectedValue_slab_internal Q N j p x hxQ f q
  have hp := (planeNVBSpatialTransfer_selectedValue_slab_internal P M j p x hxP f i).filter_mono (ae_mono hparent)
  have hd := (Lp.coeFn_sub uQ uP).filter_mono (ae_mono hμ)
  have he : ∀ᵐ t ∂volume.restrict (Q.slab q),
      (show Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)) from d) t =
          PolynomialModule.eval t (v q-u i) := by
    filter_upwards [hq, hp, hd] with t hq hp hd
    change (show Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)) from d) t = uQ t-uP t at hd
    rw [hd, hq, hp]
    exact (map_sub (PolynomialModule.eval t) (v q) (u i)).symm
  exact mappedGradient_evalLp_norm_eq_localValue ⟨2, Nat.zero_lt_succ 1⟩ Ω Q q
    (v q-u i) d he

theorem planeNVBSelected_temporalGradient_sum_le_graph_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P Q : TimePartition T)
    (M : Fin P.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (N : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {d : ℕ // 1 ≤ d})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hxP : x ∈ planeNVBConformingFESpace p (M ⟨0, P.slabCount_pos⟩))
    (hxQ : x ∈ planeNVBConformingFESpace p (N ⟨0, Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (parent : Fin Q.slabCount → Fin P.slabCount)
    (contained : ∀ q, Q.slab q ⊆ P.slab (parent q))
    (S : Finset (Fin Q.slabCount)) :
    let u := (planeNVB_projectedTime_existsUnique_internal P M j p x hxP f).choose
    let v := (planeNVB_projectedTime_existsUnique_internal Q N j p x hxQ f).choose
    (∑ q ∈ S, ‖heatPolynomialModule_evalLp_Ioc_internal _ _
      (Q.cut_strictMono q.castSucc_lt_succ)
      (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2, Nat.zero_lt_succ 1⟩ Ω)
        (v q-u (parent q)))‖^2) ≤
      ‖planeNVBSelectedGraphPointInternal Q N j p x hxQ f -
        planeNVBSelectedGraphPointInternal P M j p x hxP f‖^2 := by
  intro u v
  let d := (planeNVBSelectedAmbientXInternal Q N j p x hxQ f).val.1 -
    (planeNVBSelectedAmbientXInternal P M j p x hxP f).val.1
  calc
    _ = ∑ q ∈ S, ‖Q.overlayOpenRestrictInternal q d‖^2 := by
      apply Finset.sum_congr rfl
      intro q _
      exact planeNVBSelected_temporalGradient_local_norm_eq_internal
        P Q M N j p x hxP hxQ f (parent q) q (contained q)
    _ ≤ ‖d‖^2 := Q.selected_open_restrictions_sq_le_internal S d
    _ ≤ _ := planeNVBSelectedGraph_valueDiff_sq_le_internal
      P Q M N j p x hxP hxQ f

end SpaceTimeOptimality.Optimality
