module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeReflectedPivotAEInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerPrimitiveIBPInternal

public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- The signed zero-extended derivative field induced by reflection through
both endpoints of `(0,T)`. -/
noncomputable def heatTimeSignedReflectedDerivativeInternal
    {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  let d := (Ioo (0 : ℝ) T).indicator g
  d t - d (-t) - d (2 * T - t)

/-- On the left reflected third, only the signed left copy is present. -/
theorem heatTimeSignedReflectedDerivativeInternal_eq_left
    {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (hT : 0 < T) (g : ℝ → E)
    (t : ℝ) (ht : t ∈ Ioo (-T) 0) :
    heatTimeSignedReflectedDerivativeInternal T g t = -g (-t) := by
  have hnot_t : t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.2, h.1]
  have hmem_l : -t ∈ Ioo (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hnot_r : 2 * T - t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.2, h.2, hT]
  simp only [heatTimeSignedReflectedDerivativeInternal,
    Set.indicator_of_notMem hnot_t, Set.indicator_of_mem hmem_l,
    Set.indicator_of_notMem hnot_r]
  abel

/-- On the original middle third, the signed field is the original
derivative representative. -/
theorem heatTimeSignedReflectedDerivativeInternal_eq_middle
    {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (_hT : 0 < T) (g : ℝ → E)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    heatTimeSignedReflectedDerivativeInternal T g t = g t := by
  have hnot_l : -t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.1, h.1]
  have hnot_r : 2 * T - t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.2, h.2]
  simp only [heatTimeSignedReflectedDerivativeInternal,
    Set.indicator_of_mem ht, Set.indicator_of_notMem hnot_l,
    Set.indicator_of_notMem hnot_r]
  abel

/-- On the right reflected third, only the signed right copy is present. -/
theorem heatTimeSignedReflectedDerivativeInternal_eq_right
    {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (hT : 0 < T) (g : ℝ → E)
    (t : ℝ) (ht : t ∈ Ioo T (2 * T)) :
    heatTimeSignedReflectedDerivativeInternal T g t = -g (2 * T - t) := by
  have hnot_t : t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.1, h.2]
  have hnot_l : -t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.1, h.1, hT]
  have hmem_r : 2 * T - t ∈ Ioo (0 : ℝ) T :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [heatTimeSignedReflectedDerivativeInternal,
    Set.indicator_of_notMem hnot_t, Set.indicator_of_notMem hnot_l,
    Set.indicator_of_mem hmem_r]
  abel

/-- Integration of the left reflected derivative equals the source integral
from the original final endpoint to the reflected time. -/
theorem heatTimeSignedReflectedDerivativeInternal_integral_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T) (g : ℝ → E)
    (t : ℝ) (ht : t ∈ Icc (-T) 0) :
    (∫ s in -T..t, heatTimeSignedReflectedDerivativeInternal T g s) =
      ∫ s in T..(-t), g s := by
  have hcongr :
      (∫ s in -T..t, heatTimeSignedReflectedDerivativeInternal T g s) =
        ∫ s in -T..t, -g (-s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with s hsne hs
    have hs' : s ∈ Ioc (-T) t := by
      simpa only [uIoc_of_le ht.1] using hs
    have hs0 : s < 0 := lt_of_le_of_ne (hs'.2.trans ht.2) hsne
    exact heatTimeSignedReflectedDerivativeInternal_eq_left
      T hT g s ⟨hs'.1, hs0⟩
  rw [hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg]
  simpa only [neg_neg] using (intervalIntegral.integral_symm (-t) T).symm

/-- The middle interval recovers the original derivative integral. -/
theorem heatTimeSignedReflectedDerivativeInternal_integral_middle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T) (g : ℝ → E)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, heatTimeSignedReflectedDerivativeInternal T g s) =
      ∫ s in (0 : ℝ)..t, g s := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne T] with s hsne hs
  have hs' : s ∈ Ioc 0 t := by
    simpa only [uIoc_of_le ht.1] using hs
  have hsT : s < T := lt_of_le_of_ne (hs'.2.trans ht.2) hsne
  exact heatTimeSignedReflectedDerivativeInternal_eq_middle
    T hT g s ⟨hs'.1, hsT⟩

/-- Integration of the right reflected derivative starts at the original
final endpoint and runs back toward the initial endpoint. -/
theorem heatTimeSignedReflectedDerivativeInternal_integral_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T) (g : ℝ → E)
    (t : ℝ) (ht : t ∈ Icc T (2 * T)) :
    (∫ s in T..t, heatTimeSignedReflectedDerivativeInternal T g s) =
      ∫ s in T..(2 * T - t), g s := by
  have hcongr :
      (∫ s in T..t, heatTimeSignedReflectedDerivativeInternal T g s) =
        ∫ s in T..t, -g (2 * T - s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne (2 * T)] with s hsne hs
    have hs' : s ∈ Ioc T t := by
      simpa only [uIoc_of_le ht.1] using hs
    have hs2T : s < 2 * T := lt_of_le_of_ne (hs'.2.trans ht.2) hsne
    exact heatTimeSignedReflectedDerivativeInternal_eq_right
      T hT g s ⟨hs'.1, hs2T⟩
  rw [hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left]
  convert (intervalIntegral.integral_symm (2 * T - t) T).symm using 1 <;> ring

/-- Reflection of a continuous primitive through both endpoints has the
exact signed reflected integral increments, including both join points. -/
theorem heatTimeReflectedPrimitive_integral_increment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T) (g : ℝ → E) (G H : ℝ → E)
    (hG : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      G t - G s = ∫ x in s..t, g x)
    (hHl : ∀ t ∈ Icc (-T) 0, H t = G (-t))
    (hHm : ∀ t ∈ Icc 0 T, H t = G t)
    (hHr : ∀ t ∈ Icc T (2 * T), H t = G (2 * T - t))
    (hg : IntervalIntegrable g volume 0 T)
    (hD : IntervalIntegrable
      (heatTimeSignedReflectedDerivativeInternal T g) volume (-T) (2 * T))
    (t : ℝ) (ht : t ∈ Icc (-T) (2 * T)) :
    H t - H (-T) =
      ∫ s in -T..t, heatTimeSignedReflectedDerivativeInternal T g s := by
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl _, hT.le⟩
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_refl _⟩
  have hT2 : -T ≤ 2 * T := by linarith
  have hDsub (a b : ℝ) (hab : -T ≤ a) (hba : a ≤ b) (hb : b ≤ 2 * T) :
      IntervalIntegrable (heatTimeSignedReflectedDerivativeInternal T g)
        volume a b := by
    apply hD.mono_set
    simpa only [uIcc_of_le hba, uIcc_of_le hT2] using
      (Icc_subset_Icc hab hb)
  rcases le_total t 0 with ht0 | ht0
  · have htl : t ∈ Icc (-T) 0 := ⟨ht.1, ht0⟩
    rw [hHl t htl, hHl (-T) ⟨le_refl _, by linarith⟩,
      heatTimeSignedReflectedDerivativeInternal_integral_left T hT g t htl]
    simpa only [neg_neg] using hG T hTT (-t)
      ⟨by linarith [ht0], by linarith [ht.1]⟩
  · rcases le_total t T with htT | htT
    · have htm : t ∈ Icc (0 : ℝ) T := ⟨ht0, htT⟩
      rw [hHm t htm, hHl (-T) ⟨le_refl _, by linarith⟩]
      simp only [neg_neg]
      have hDleft := hDsub (-T) 0 (le_refl _) (by linarith) (by linarith)
      have hDmid := hDsub 0 t (by linarith) ht0 (by linarith [htT])
      rw [← intervalIntegral.integral_add_adjacent_intervals hDleft hDmid,
        heatTimeSignedReflectedDerivativeInternal_integral_left T hT g 0
          ⟨by linarith, le_refl _⟩,
        heatTimeSignedReflectedDerivativeInternal_integral_middle T hT g t htm]
      simp only [neg_zero]
      have hgT0 : IntervalIntegrable g volume T 0 := hg.symm
      have hg0t : IntervalIntegrable g volume 0 t := by
        apply hg.mono_set
        simpa only [uIcc_of_le ht0, uIcc_of_le hT.le] using
          (Icc_subset_Icc le_rfl htT)
      rw [intervalIntegral.integral_add_adjacent_intervals hgT0 hg0t]
      exact hG T hTT t htm
    · have htr : t ∈ Icc T (2 * T) := ⟨htT, ht.2⟩
      rw [hHr t htr, hHl (-T) ⟨le_refl _, by linarith⟩]
      simp only [neg_neg]
      have hDleft := hDsub (-T) 0 (le_refl _) (by linarith) (by linarith)
      have hDmid := hDsub 0 T (by linarith) hT.le (by linarith)
      have hDright := hDsub T t (by linarith) htT ht.2
      have hDleftmid := hDsub (-T) T (le_refl _) (by linarith) (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals hDleftmid hDright]
      rw [← intervalIntegral.integral_add_adjacent_intervals hDleft hDmid]
      rw [heatTimeSignedReflectedDerivativeInternal_integral_left T hT g 0
          ⟨by linarith, le_refl _⟩,
        heatTimeSignedReflectedDerivativeInternal_integral_middle T hT g T hTT,
        heatTimeSignedReflectedDerivativeInternal_integral_right T hT g t htr]
      simp only [neg_zero]
      have hcancel : (∫ x in T..(0 : ℝ), g x) + (∫ x in (0 : ℝ)..T, g x) = 0 := by
        rw [intervalIntegral.integral_symm]
        abel
      rw [hcancel, zero_add]
      exact hG T hTT (2 * T - t)
        ⟨by linarith [ht.2], by linarith [htT]⟩

/-- The actual weak-time graph pair has exact reflected `V*` increments on
the enlarged closed time interval. The piecewise definition uses the
continuous FTC representative and has no artificial endpoint condition. -/
theorem heatWeakTimeGraph_reflectedIncrement_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    ∃ G : ℝ → SpatialH10Dual n Ω,
      ContinuousOn G (Icc 0 tEnd.val) ∧
      (G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from
            heatTimePivotLpInternal n Ω tEnd p.val.1)) ∧
      let H : ℝ → SpatialH10Dual n Ω := fun t =>
        if t ≤ 0 then G (-t)
        else if t ≤ tEnd.val then G t
        else G (2 * tEnd.val - t)
      ∀ t ∈ Icc (-tEnd.val) (2 * tEnd.val),
        H t - H (-tEnd.val) =
          ∫ s in -tEnd.val..t,
            heatTimeSignedReflectedDerivativeInternal tEnd.val
              (show Lp (SpatialH10Dual n Ω) 2
                (volume.restrict (Ioo 0 tEnd.val)) from p.val.2) s := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let d : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) := p.val.2
  let D : ℝ → SpatialH10Dual n Ω :=
    heatTimeSignedReflectedDerivativeInternal tEnd.val d
  have hdInt : Integrable (d : ℝ → SpatialH10Dual n Ω)
      (volume.restrict (Ioo 0 tEnd.val)) :=
    (Lp.memLp d).integrable (by norm_num)
  have hdII : IntervalIntegrable (d : ℝ → SpatialH10Dual n Ω)
      volume 0 tEnd.val :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le tEnd.property.le).2 hdInt
  have hDmem : MemLp D 2 volume := by
    change MemLp (fun t =>
      (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω) t -
      (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω) (-t) -
      (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω)
        (2 * tEnd.val - t)) 2 volume
    simpa only [d] using
      (heatWeakTimeGraphDerivative_signedEndpointReflections_memLp_internal
        n Ω tEnd p)
  have hDint : Integrable D (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) :=
    (hDmem.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hDII : IntervalIntegrable D volume (-tEnd.val) (2 * tEnd.val) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [tEnd.property])).2 hDint
  obtain ⟨G, hGc, hGae, hGinc⟩ :=
    heatWeakTimeVDualFTCInternal n Ω tEnd p.val.1 p.val.2 p.property
  let H : ℝ → SpatialH10Dual n Ω := fun t =>
    if t ≤ 0 then G (-t)
    else if t ≤ tEnd.val then G t
    else G (2 * tEnd.val - t)
  have hHl : ∀ t ∈ Icc (-tEnd.val) 0, H t = G (-t) := by
    intro t ht
    simp only [H, if_pos ht.2]
  have hHm : ∀ t ∈ Icc 0 tEnd.val, H t = G t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      simp [H]
    · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      simp [H, not_le.mpr hpos, ht.2]
  have hHr : ∀ t ∈ Icc tEnd.val (2 * tEnd.val),
      H t = G (2 * tEnd.val - t) := by
    intro t ht
    by_cases htT : t = tEnd.val
    · subst t
      have hT := tEnd.property
      simp [H, not_le.mpr hT, show 2 * tEnd.val - tEnd.val = tEnd.val by ring]
    · have hTlt : tEnd.val < t :=
        lt_of_le_of_ne ht.1 (Ne.symm htT)
      have hpos : 0 < t := lt_trans tEnd.property hTlt
      simp [H, not_le.mpr hpos, not_le.mpr hTlt]
  refine ⟨G, hGc, hGae, ?_⟩
  dsimp
  intro t ht
  exact heatTimeReflectedPrimitive_integral_increment
    tEnd.val tEnd.property d G H hGinc hHl hHm hHr hdII hDII t ht

/-- A primitive increment formula on a finite interval yields the exact
compact-test weak derivative identity, without endpoint conditions on the
primitive or its integrable derivative. -/
theorem heatReflectedPrimitive_compactTestIBP_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b)
    (g : Lp E 2 (volume.restrict (Ioo a b))) (H : ℝ → E)
    (hinc : ∀ t ∈ Icc a b,
      H t - H a = ∫ s in a..t, (g s : E))
    (φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    (∫ t : ℝ, (φ t) • (g t : E) ∂(volume.restrict (Ioo a b))) =
      -(∫ t : ℝ, (deriv φ t) • H t ∂(volume.restrict (Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let F : ℝ → E := fun t => ∫ s in a..t, (g s : E)
  have hgII : IntervalIntegrable (g : ℝ → E) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp g).integrable (by norm_num))
  have hFc : ContinuousOn F (Icc a b) := by
    simpa only [F, uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hgII
        (show a ∈ uIcc a b by simp [uIcc_of_le hab.le, hab.le])
  have hFInt : Integrable F μ :=
    (hFc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hφ'c : Continuous (deriv φ) := φ.contDiff.continuous_deriv (by simp)
  have hφ'cc : HasCompactSupport (deriv φ) := φ.hasCompactSupport.deriv
  have hφ'Int : Integrable (deriv φ) μ :=
    (hφ'c.integrable_of_hasCompactSupport hφ'cc).mono_measure Measure.restrict_le_self
  have hconstInt : Integrable (fun t : ℝ => (deriv φ t) • H a) μ :=
    hφ'Int.smul_const (H a)
  have hFtermInt : Integrable (fun t : ℝ => (deriv φ t) • F t) μ :=
    hFInt.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ'c hφ'cc
  have hHae : ∀ᵐ t ∂μ, H t = H a + F t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    calc
      H t = (H t - H a) + H a := by abel
      _ = F t + H a := by rw [hinc t ⟨ht.1.le, ht.2.le⟩]
      _ = H a + F t := add_comm _ _
  have hφ'zero : (∫ t : ℝ, deriv φ t ∂μ) = 0 := by
    change (∫ t : ℝ, deriv φ t ∂(volume.restrict (Ioo a b))) = 0
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    have hderiv : (∫ t in a..b, deriv φ t) = φ b - φ a :=
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => (φ.contDiff.differentiable (by simp)) t)
        (hφ'c.intervalIntegrable a b)
    rw [hderiv]
    have ha : φ a = 0 := φ.zero_on_compl (by simp)
    have hb : φ b = 0 := φ.zero_on_compl (by simp)
    simp [ha, hb]
  have hHInt :
      (∫ t : ℝ, (deriv φ t) • H t ∂μ) =
        ∫ t : ℝ, (deriv φ t) • F t ∂μ := by
    calc
      (∫ t : ℝ, (deriv φ t) • H t ∂μ) =
          ∫ t : ℝ, ((deriv φ t) • H a + (deriv φ t) • F t) ∂μ := by
            apply integral_congr_ae
            filter_upwards [hHae] with t ht
            rw [ht, smul_add]
      _ = (∫ t : ℝ, (deriv φ t) • H a ∂μ) +
          (∫ t : ℝ, (deriv φ t) • F t ∂μ) :=
            integral_add hconstInt hFtermInt
      _ = _ := by rw [integral_smul_const, hφ'zero, zero_smul, zero_add]
  have hprim := heatBochnerPrimitiveIBPInternal a b hab g φ
  change (∫ t : ℝ, (deriv φ t) • F t ∂μ) =
    -(∫ t : ℝ, (φ t) • (g t : E) ∂μ) at hprim
  change (∫ t : ℝ, (φ t) • (g t : E) ∂μ) =
    -(∫ t : ℝ, (deriv φ t) • H t ∂μ)
  rw [hHInt]
  rw [hprim]
  simp

/-- The compact-test identity also holds for an arbitrary `MemLp`
representative, with no dependence on the canonical pointwise choice made by
`Lp.toLp`. -/
theorem heatReflectedPrimitive_compactTestIBP_memLp_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b)
    (g : ℝ → E) (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (H : ℝ → E)
    (hinc : ∀ t ∈ Icc a b,
      H t - H a = ∫ s in a..t, g s)
    (φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    (∫ t : ℝ, (φ t) • g t ∂(volume.restrict (Ioo a b))) =
      -(∫ t : ℝ, (deriv φ t) • H t ∂(volume.restrict (Ioo a b))) := by
  let q : Lp E 2 (volume.restrict (Ioo a b)) := hg.toLp g
  have hqae : (q : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] g := hg.coeFn_toLp
  have hqwhole : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo a b → q s = g s :=
    ae_imp_of_ae_restrict hqae
  have hincq : ∀ t ∈ Icc a b,
      H t - H a = ∫ s in a..t, (q s : E) := by
    intro t ht
    rw [hinc t ht]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hqwhole, (volume : Measure ℝ).ae_ne b] with s hs hsne hsI
    have hsI' : s ∈ Ioc a t := by
      simpa only [uIoc_of_le ht.1] using hsI
    have hsb : s < b := lt_of_le_of_ne (hsI'.2.trans ht.2) hsne
    exact (hs ⟨hsI'.1, hsb⟩).symm
  have hIBP := heatReflectedPrimitive_compactTestIBP_internal a b hab q H hincq φ
  change (∫ t : ℝ, (φ t) • (q t : E) ∂(volume.restrict (Ioo a b))) =
    -(∫ t : ℝ, (deriv φ t) • H t ∂(volume.restrict (Ioo a b))) at hIBP
  calc
    (∫ t : ℝ, (φ t) • g t ∂(volume.restrict (Ioo a b))) =
        ∫ t : ℝ, (φ t) • (q t : E) ∂(volume.restrict (Ioo a b)) := by
          apply integral_congr_ae
          filter_upwards [hqae] with t ht
          rw [ht]
    _ = _ := hIBP

/-- The signed reflected derivative of every exact graph pair satisfies a
local compact-test integration-by-parts identity on `(-T,2T)` against its
actual piecewise FTC representative. Identifying that representative with
the reflected spatial pivot is a separate AE equality. -/
theorem heatWeakTimeGraph_reflectedCompactTestIBP_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let D : ℝ → SpatialH10Dual n Ω :=
      heatTimeSignedReflectedDerivativeInternal tEnd.val
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
    ∃ H : ℝ → SpatialH10Dual n Ω,
      ∀ φ : TestFunction
        (⟨Ioo (-tEnd.val) (2 * tEnd.val), isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
        (∫ t : ℝ, (φ t) • D t
          ∂(volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val)))) =
          -(∫ t : ℝ, (deriv φ t) • H t
            ∂(volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val)))) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let d : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) := p.val.2
  let D : ℝ → SpatialH10Dual n Ω :=
    heatTimeSignedReflectedDerivativeInternal tEnd.val d
  have hDmem : MemLp D 2
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) := by
    have hDwhole : MemLp D 2 volume := by
      change MemLp (fun t =>
        (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω) t -
        (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω) (-t) -
        (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω)
          (2 * tEnd.val - t)) 2 volume
      simpa only [d] using
        (heatWeakTimeGraphDerivative_signedEndpointReflections_memLp_internal
          n Ω tEnd p)
    exact hDwhole.mono_measure Measure.restrict_le_self
  obtain ⟨G, _hGc, _hGae, hinc⟩ :=
    heatWeakTimeGraph_reflectedIncrement_internal n Ω tEnd p
  let H : ℝ → SpatialH10Dual n Ω := fun t =>
    if t ≤ 0 then G (-t)
    else if t ≤ tEnd.val then G t
    else G (2 * tEnd.val - t)
  have hinc' : ∀ t ∈ Icc (-tEnd.val) (2 * tEnd.val),
      H t - H (-tEnd.val) = ∫ s in -tEnd.val..t, D s := by
    simpa only [H, D, d] using hinc
  dsimp
  refine ⟨H, ?_⟩
  intro φ
  exact heatReflectedPrimitive_compactTestIBP_memLp_internal
    (-tEnd.val) (2 * tEnd.val) (by linarith [tEnd.property])
    D hDmem H hinc' φ

/-- The piecewise representative used by the exact increment theorem is
almost everywhere the spatial pivot of the actual three-piece reflected
`L²(V)` value representative. -/
theorem heatWeakTimeGraph_piecewiseReflectedPivot_ae_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd)
    (G : ℝ → SpatialH10Dual n Ω)
    (hGae : G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from
          heatTimePivotLpInternal n Ω tEnd p.val.1)) :
    let f : ℝ → SpatialH10 n Ω :=
      (Ioo (0 : ℝ) tEnd.val).indicator
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)
    let H : ℝ → SpatialH10Dual n Ω := fun t =>
      if t ≤ 0 then G (-t)
      else if t ≤ tEnd.val then G t
      else G (2 * tEnd.val - t)
    H =ᵐ[volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))]
      (fun t => spatialGelfandPivotCLMInternal n Ω
        (spatialH10ValueContinuousInternal n Ω
          (f t + f (-t) + f (2 * tEnd.val - t)))) := by
  dsimp
  let u : Lp (SpatialH10 n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) := p.val.1
  let f : ℝ → SpatialH10 n Ω := (Ioo (0 : ℝ) tEnd.val).indicator u
  let H : ℝ → SpatialH10Dual n Ω := fun t =>
    if t ≤ 0 then G (-t)
    else if t ≤ tEnd.val then G t
    else G (2 * tEnd.val - t)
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
  apply (ae_restrict_iff' measurableSet_Ioo).2
  filter_upwards [hmid, hleft, hright,
    (volume : Measure ℝ).ae_ne 0,
    (volume : Measure ℝ).ae_ne tEnd.val] with t hm hl hr hn0 hnT
  intro ht
  by_cases ht0 : t < 0
  · have hneg : -t ∈ Ioo (0 : ℝ) tEnd.val :=
      ⟨by linarith, by linarith [ht.1]⟩
    have hnot_t : t ∉ Ioo (0 : ℝ) tEnd.val := by
      intro h
      linarith [ht0, h.1]
    have hnot_r : 2 * tEnd.val - t ∉ Ioo (0 : ℝ) tEnd.val := by
      intro h
      linarith [ht0, h.2, tEnd.property]
    simp only [H, if_pos ht0.le]
    rw [hl hneg]
    simp only [f, u, Set.indicator_of_notMem hnot_t,
      Set.indicator_of_mem hneg, Set.indicator_of_notMem hnot_r,
      zero_add, add_zero]
  · by_cases htT : t < tEnd.val
    · have hpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht0) (Ne.symm hn0)
      have hmem : t ∈ Ioo (0 : ℝ) tEnd.val := ⟨hpos, htT⟩
      have hnot_l : -t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [hpos, h.1]
      have hnot_r : 2 * tEnd.val - t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [htT, h.2]
      simp only [H, if_neg (not_le.mpr hpos), if_pos htT.le]
      rw [hm hmem]
      simp only [f, u, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem hnot_l,
        Set.indicator_of_notMem hnot_r, add_zero]
    · have hTlt : tEnd.val < t :=
        lt_of_le_of_ne (le_of_not_gt htT) (Ne.symm hnT)
      have href : 2 * tEnd.val - t ∈ Ioo (0 : ℝ) tEnd.val :=
        ⟨by linarith [ht.2], by linarith [hTlt]⟩
      have hnot_t : t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [hTlt, h.2]
      have hnot_l : -t ∉ Ioo (0 : ℝ) tEnd.val := by
        intro h
        linarith [hTlt, h.1, tEnd.property]
      have hpos : 0 < t := lt_trans tEnd.property hTlt
      simp only [H, if_neg (not_le.mpr hpos), if_neg (not_le.mpr hTlt)]
      rw [hr href]
      simp only [f, u, Set.indicator_of_notMem hnot_t,
        Set.indicator_of_notMem hnot_l,
        Set.indicator_of_mem href, zero_add]

/-- The actual reflected `L²(V)` value and signed `L²(V*)` derivative form
a weak-time derivative pair on the enlarged open interval. The compact
scalar tests are supported inside that interval, so no outer-endpoint jump
is silently discarded. -/
theorem heatWeakTimeGraph_reflectedLocalWeakDerivative_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let f : ℝ → SpatialH10 n Ω :=
      (Ioo (0 : ℝ) tEnd.val).indicator
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)
    let D : ℝ → SpatialH10Dual n Ω :=
      heatTimeSignedReflectedDerivativeInternal tEnd.val
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
    ∃ H : ℝ → SpatialH10Dual n Ω,
      H =ᵐ[volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))]
        (fun t => spatialGelfandPivotCLMInternal n Ω
          (spatialH10ValueContinuousInternal n Ω
            (f t + f (-t) + f (2 * tEnd.val - t)))) ∧
      ∀ φ : TestFunction
        (⟨Ioo (-tEnd.val) (2 * tEnd.val), isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
        (∫ t : ℝ, (φ t) • D t
          ∂(volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val)))) =
          -(∫ t : ℝ, (deriv φ t) • H t
            ∂(volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val)))) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let d : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) := p.val.2
  let D : ℝ → SpatialH10Dual n Ω :=
    heatTimeSignedReflectedDerivativeInternal tEnd.val d
  have hDmem : MemLp D 2
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) := by
    have hDwhole : MemLp D 2 volume := by
      change MemLp (fun t =>
        (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω) t -
        (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω) (-t) -
        (Ioo (0 : ℝ) tEnd.val).indicator (d : ℝ → SpatialH10Dual n Ω)
          (2 * tEnd.val - t)) 2 volume
      simpa only [d] using
        (heatWeakTimeGraphDerivative_signedEndpointReflections_memLp_internal
          n Ω tEnd p)
    exact hDwhole.mono_measure Measure.restrict_le_self
  obtain ⟨G, _hGc, hGae, hinc⟩ :=
    heatWeakTimeGraph_reflectedIncrement_internal n Ω tEnd p
  let H : ℝ → SpatialH10Dual n Ω := fun t =>
    if t ≤ 0 then G (-t)
    else if t ≤ tEnd.val then G t
    else G (2 * tEnd.val - t)
  have hinc' : ∀ t ∈ Icc (-tEnd.val) (2 * tEnd.val),
      H t - H (-tEnd.val) = ∫ s in -tEnd.val..t, D s := by
    simpa only [H, D, d] using hinc
  have hPivotAE :=
    heatWeakTimeGraph_piecewiseReflectedPivot_ae_internal n Ω tEnd p G hGae
  dsimp
  refine ⟨H, ?_, ?_⟩
  · simpa only [H] using hPivotAE
  · intro φ
    exact heatReflectedPrimitive_compactTestIBP_memLp_internal
      (-tEnd.val) (2 * tEnd.val) (by linarith [tEnd.property])
      D hDmem H hinc' φ

end SpaceTimeOptimality.Optimality
