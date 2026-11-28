module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeReflectedWeakDerivativeInternal

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- An almost-everywhere fact on the actual time interval transports through
reflection at the initial endpoint, with its interval membership retained. -/
theorem heatTimeAE_reflectLeft_internal
    (T : ℝ) (P : ℝ → Prop)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) :
    ∀ᵐ t ∂(volume : Measure ℝ), -t ∈ Ioo (0 : ℝ) T → P (-t) := by
  have hwhole : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0 : ℝ) T → P t :=
    ae_imp_of_ae_restrict h
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    hwhole

/-- The same transport through reflection at the final endpoint. -/
theorem heatTimeAE_reflectRight_internal
    (T : ℝ) (P : ℝ → Prop)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      2 * T - t ∈ Ioo (0 : ℝ) T → P (2 * T - t) := by
  have hwhole : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0 : ℝ) T → P t :=
    ae_imp_of_ae_restrict h
  exact ((volume : Measure ℝ).measurePreserving_sub_left (2 * T)).quasiMeasurePreserving.ae
    hwhole

/-- The time-pivot map acts pointwise almost everywhere through the
two actual spatial continuous maps. -/
theorem heatTimePivotLpInternal_coeFn_ae_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (u : HeatTimeL2V n Ω tEnd) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 tEnd.val),
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from
          heatTimePivotLpInternal n Ω tEnd u) t =
        spatialGelfandPivotCLMInternal n Ω
          (spatialH10ValueContinuousInternal n Ω
            ((show Lp (SpatialH10 n Ω) 2
              (volume.restrict (Ioo 0 tEnd.val)) from u) t)) := by
  have hEq :
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from
          heatTimePivotLpInternal n Ω tEnd u) =
        (spatialGelfandPivotCLMInternal n Ω).compLp
          ((spatialH10ValueContinuousInternal n Ω).compLp
            (show Lp (SpatialH10 n Ω) 2
              (volume.restrict (Ioo 0 tEnd.val)) from u)) := by
    rw [heatTimePivotLpInternal_eq_compLpL]
    rfl
  have h1 := (spatialH10ValueContinuousInternal n Ω).coeFn_compLp
    (show Lp (SpatialH10 n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) from u)
  have h2 := (spatialGelfandPivotCLMInternal n Ω).coeFn_compLp
    ((spatialH10ValueContinuousInternal n Ω).compLp
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from u))
  filter_upwards [h1, h2] with t ht1 ht2
  rw [hEq]
  rw [ht2, ht1]

/-- The continuous folded representative of an exact graph pair agrees
almost everywhere on the enlarged time interval with the spatial pivot of
the three reflected `V`-valued pieces. -/
theorem heatWeakTimeGraph_reflectedPivot_ae_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let f : ℝ → SpatialH10 n Ω :=
      (Ioo (0 : ℝ) tEnd.val).indicator
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)
    ∃ G : ℝ → SpatialH10Dual n Ω,
      ContinuousOn
        (fun t => G (heatTimeEndpointFoldInternal tEnd.val t))
        (Icc (-tEnd.val) (2 * tEnd.val)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val)),
        G (heatTimeEndpointFoldInternal tEnd.val t) =
          spatialGelfandPivotCLMInternal n Ω
            (spatialH10ValueContinuousInternal n Ω
              (f t + f (-t) + f (2 * tEnd.val - t)))) := by
  dsimp
  obtain ⟨G, hGae, hGc, hGl, hGm, hGr⟩ :=
    heatWeakTimeGraph_reflectedVDualRepresentative_internal n Ω tEnd p
  let u : Lp (SpatialH10 n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) := p.val.1
  let f : ℝ → SpatialH10 n Ω := (Ioo (0 : ℝ) tEnd.val).indicator u
  have hbase : ∀ᵐ t ∂volume.restrict (Ioo 0 tEnd.val),
      G t = spatialGelfandPivotCLMInternal n Ω
        (spatialH10ValueContinuousInternal n Ω (u t)) := by
    filter_upwards [hGae,
      heatTimePivotLpInternal_coeFn_ae_internal n Ω tEnd p.val.1] with t h1 h2
    exact h1.trans h2
  have hmid := ae_imp_of_ae_restrict hbase
  have hleft := heatTimeAE_reflectLeft_internal tEnd.val
    (fun t => G t = spatialGelfandPivotCLMInternal n Ω
      (spatialH10ValueContinuousInternal n Ω (u t))) hbase
  have hright := heatTimeAE_reflectRight_internal tEnd.val
    (fun t => G t = spatialGelfandPivotCLMInternal n Ω
      (spatialH10ValueContinuousInternal n Ω (u t))) hbase
  refine ⟨G, hGc, (ae_restrict_iff' measurableSet_Ioo).2 ?_⟩
  filter_upwards [hmid, hleft, hright,
    (volume : Measure ℝ).ae_ne 0,
    (volume : Measure ℝ).ae_ne tEnd.val] with t hm hl hr hn0 hnT
  intro ht
  by_cases ht0 : t < 0
  · have htl : t ∈ Icc (-tEnd.val) 0 := ⟨by linarith [ht.1], by linarith⟩
    have hneg : -t ∈ Ioo (0 : ℝ) tEnd.val := ⟨by linarith, by linarith [ht.1]⟩
    have hnot_t : t ∉ Ioo (0 : ℝ) tEnd.val := by
      intro h
      exact (not_lt_of_ge (le_of_lt ht0)) h.1
    have hnot_r : 2 * tEnd.val - t ∉ Ioo (0 : ℝ) tEnd.val := by
      intro h
      have hT := tEnd.property
      linarith [h.2]
    rw [hGl t htl, hl hneg]
    simp only [f, u, Set.indicator_of_notMem hnot_t,
      Set.indicator_of_mem hneg, Set.indicator_of_notMem hnot_r,
      zero_add, add_zero]
  · by_cases htT : t < tEnd.val
    · have hpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht0) (Ne.symm hn0)
      have htm : t ∈ Icc 0 tEnd.val := ⟨hpos.le, htT.le⟩
      have hmem : t ∈ Ioo (0 : ℝ) tEnd.val := ⟨hpos, htT⟩
      have hnot_l : -t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [h.1]
      have hnot_r : 2 * tEnd.val - t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [h.2]
      rw [hGm t htm, hm hmem]
      simp only [f, u, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem hnot_l,
        Set.indicator_of_notMem hnot_r, add_zero]
    · have hTlt : tEnd.val < t :=
        lt_of_le_of_ne (le_of_not_gt htT) (Ne.symm hnT)
      have htr : t ∈ Icc tEnd.val (2 * tEnd.val) :=
        ⟨hTlt.le, ht.2.le⟩
      have href : 2 * tEnd.val - t ∈ Ioo (0 : ℝ) tEnd.val :=
        ⟨by linarith [ht.2], by linarith [hTlt]⟩
      have hnot_t : t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [h.2]
      have hnot_l : -t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [h.1, tEnd.property]
      rw [hGr t htr, hr href]
      simp only [f, u, Set.indicator_of_notMem hnot_t,
        Set.indicator_of_notMem hnot_l,
        Set.indicator_of_mem href, zero_add]

end SpaceTimeOptimality.Optimality
