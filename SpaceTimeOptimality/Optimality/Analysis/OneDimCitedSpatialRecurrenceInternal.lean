module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialMassInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialTemporalMassInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelMarkedOutputRecurrenceInternal

/-! Conditional, mesh-uniform recomputed estimator recurrence using the
source's cited A1x/A2x propositions and the proved physical temporal and
spatial patch accounting. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual legal marked successor has a strict old-estimator factor
and a graph-energy perturbation constant independent of its mesh, marks,
load, initial value, and tie choices. This theorem is explicitly
conditional on the two unasserted source spatial propositions. -/
theorem oneDimCitedSpatial_markedOutput_recurrence_internal
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Λ1 Λ2 : ℝ)
    (hΛ1 : 0 < Λ1) (hΛ2 : 0 < Λ2)
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P load)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k
      Cgrad CrCFL P hP Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val)
        (fun q => (η (.inr q)).val) θ.val M)
    (U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (hOut : Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val)
    (hAtProvider : ∀ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
      e.val.val =
        (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP U load u₀).val.val -
          (oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀).val.val →
      OneDimCitedSpatialAtInternal p k Λ1 Λ2 domain roots tEnd Cgrad CrCFL
        P hP Q U load u₀ e) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k
      Cgrad CrCFL P hP A load u₀ hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k
      Cgrad CrCFL P hP A load u₀
    let a := (1 + θ.val / 4) * (1 - θ.val / 2)
    0 < a ∧ a < 1 ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val - (sol Q).val.val ∧
        (η U) ^ 2 ≤ a * (η Q) ^ 2 +
          (1 + 4 / θ.val) *
            (4 * (k.val : ℝ) / (2 * (k.val : ℝ) - 1) + Λ1 ^ 2 + Λ2 ^ 2) *
              heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩
                domain.openDomain tEnd
                (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :=
    spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by
    unfold SpatialH10Dual; infer_instance
  intro η sol a
  obtain ⟨ha,ha',href,hne,e,he,_⟩ := oneDimModel_markedOutput_graph_recurrence_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload θ M hpos hm U hOut
  refine ⟨ha,ha',href,hne,e,he,?_⟩
  let δ := θ.val / 4
  have hδ : 0 < δ := div_pos θ.property.1 (by norm_num)
  let c := 4 * (k.val : ℝ) / (2 * (k.val : ℝ) - 1)
  have hk : (2 : ℝ) ≤ k.val := by exact_mod_cast k.property
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith only [hk])
  let E := heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩
    domain.openDomain tEnd (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e)
  obtain ⟨d,w,hfield,hred⟩ := oneDimCitedSpatial_temporalMass_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q U href M.toLeft M.toRight hOut
      load u₀ hload
  let mass := fun s : Fin U.val.time.slabCount =>
    ‖d s‖ ^ 2 + heatSlabDataOscillationInternal (k.val - 2) _ _
      (U.val.time.cut_strictMono s.castSucc_lt_succ) (w s)
  let timeU := fun s : Fin U.val.time.slabCount =>
    (oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k
      Cgrad CrCFL P hP U load u₀ hload s).val
  let timeQ := fun i : Fin Q.val.time.slabCount =>
    (oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k
      Cgrad CrCFL P hP Q load u₀ hload i).val
  let spaceU := fun q : U.val.PrismTag => oneDimRadauPrismTagSqInternal U.val p k (sol U) load q
  let spaceQ := fun q : Q.val.PrismTag => oneDimRadauPrismTagSqInternal Q.val p k (sol Q) load q
  have hspace := oneDimCitedSpatial_markedOutput_mass_of_at_internal
    p k CrCFL Λ1 Λ2 hΛ1 hΛ2 domain roots tEnd Cgrad P hP Q U href
      M.toLeft M.toRight hOut load u₀ e he (hAtProvider e he) δ hδ
  change (∑ q, spaceU q) ≤
    (1 + δ) * ((∑ q ∈ M.toRightᶜ, spaceQ q) +
      (1 / 2 : ℝ) * (∑ q ∈ M.toRight, spaceQ q)) +
      (1 + 1 / δ) * (Λ1 ^ 2 + Λ2 ^ 2) * E at hspace
  change (∑ s, mass s) + (1 / 2 : ℝ) * (∑ i ∈ M.toLeft, timeQ i) ≤
    ∑ i, timeQ i at hred
  let B : Finset (Fin U.val.time.slabCount) := Finset.univ
  obtain ⟨d',w',hfield',ht⟩ :=
    oneDimRadauModelTimeIndicator_perturbationOnPatch_sharp_internal
      domain roots tEnd p k Cgrad CrCFL P hP Q U load u₀ hload href B
  have hD (s : B) := oneDimFixedTrialSlabGradientDefect_unique_internal
    domain roots tEnd Q.val p k (sol Q) U.val s.val
      (hfield' s).1 (hfield s.val).1
  have hW (s : B) :=
    (oneDimLoadDerivative_existsUnique_on_reachable_slab domain roots tEnd k
      P U.val U.property.1 load
      ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots tEnd P load).mpr hload)
      s.val).unique (hfield' s).2 (hfield s.val).2
  simp_rw [hD,hW] at ht
  have hregion : (⋃ s : B, U.val.time.slab s.val) = Ioc 0 tEnd.val := by
    rw [← U.val.time.iUnion_slab_eq_Ioc]
    ext t
    simp [B]
  let Z := ∫ t in Ioc 0 tEnd.val,
    oneDimTrialGradientChangeDensityInternal domain roots tEnd p k
      Q.val U.val (sol Q) (sol U) t
  change |Real.sqrt (∑ s : B, timeU s.val) -
    Real.sqrt (∑ s : B, mass s.val)| ≤ Real.sqrt c * Real.sqrt _ at ht
  rw [hregion] at ht
  have ht' : |Real.sqrt (∑ s, timeU s) - Real.sqrt (∑ s, mass s)| ≤
      Real.sqrt c * Real.sqrt Z := by
    simpa only [B,Finset.sum_coe_sort] using ht
  have hZ : 0 ≤ Z := integral_nonneg fun t => sq_nonneg _
  have htimepos : 0 ≤ ∑ s, timeU s :=
    Finset.sum_nonneg fun s _ => (oneDimRadauModelTimeIndicatorSqInternal
      domain roots tEnd p k Cgrad CrCFL P hP U load u₀ hload s).property
  have hmasspos : 0 ≤ ∑ s, mass s :=
    Finset.sum_nonneg fun s _ => add_nonneg (sq_nonneg _)
      (heatSlabDataOscillationInternal_nonneg ..)
  have htle : Real.sqrt (∑ s, timeU s) ≤
      Real.sqrt (∑ s, mass s) + Real.sqrt c * Real.sqrt Z := by
    linarith only [ht', le_abs_self
      (Real.sqrt (∑ s, timeU s) - Real.sqrt (∑ s, mass s))]
  have htime := oneDimCitedSpatial_patch_sq_young_internal
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ htle
  rw [Real.sq_sqrt htimepos, Real.sq_sqrt hmasspos,
    mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hZ] at htime
  have hZX := oneDimTrialGradientChange_le_ambient_internal p k Q.val U.val
    (sol Q) (sol U) e he
  have hw : 0 ≤ 1 + 1 / δ :=
    add_nonneg zero_le_one (div_nonneg (by norm_num) hδ.le)
  have htime' : (∑ s, timeU s) ≤
      (1 + δ) * (∑ s, mass s) + (1 + 1 / δ) * c * E :=
    htime.trans (by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hZX hc) hw
      simpa only [mul_assoc] using add_le_add le_rfl hmul)
  let ηloc := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k
    Cgrad CrCFL P hP Q load u₀ hload
  have hsum : (∑ i, timeQ i) + (∑ q, spaceQ q) = (η Q) ^ 2 := by
    rw [Fintype.sum_sigma]
    exact (oneDimRadauModelEstimatorInternal_sq domain roots tEnd p k
      Cgrad CrCFL P hP Q load u₀ hload).symm
  have hbulk : θ.val * (η Q) ^ 2 ≤
      (∑ i ∈ M.toLeft, timeQ i) + (∑ q ∈ M.toRight, spaceQ q) := by
    change θ.val * Q.val.bulkTotalSq timeQ spaceQ ≤
      Q.val.bulkMarkedSq timeQ spaceQ M at hm
    rw [Q.val.bulkTotalSq_eq,
      ← Finset.toLeft_disjSum_toRight (u := M),
      Q.val.bulkMarkedSq_disjSum] at hm
    simpa only [← hsum,Fintype.sum_sigma] using hm
  have hfixed : (∑ s, mass s) +
      ((∑ q ∈ M.toRightᶜ, spaceQ q) +
        (1 / 2 : ℝ) * (∑ q ∈ M.toRight, spaceQ q)) ≤
      (1 - θ.val / 2) * (η Q) ^ 2 := by
    have hsplit := Finset.sum_add_sum_compl M.toRight spaceQ
    rw [add_comm] at hsplit
    linarith only [hred, hsplit, hsum, hbulk]
  have hηU : (η U) ^ 2 = (∑ s, timeU s) + (∑ q, spaceU q) := by
    rw [Fintype.sum_sigma]
    exact oneDimRadauModelEstimatorInternal_sq domain roots tEnd p k
      Cgrad CrCFL P hP U load u₀ hload
  have hδcoef : 0 ≤ 1 + δ := by linarith only [hδ]
  have hcombined : (η U) ^ 2 ≤
      (1 + δ) * (1 - θ.val / 2) * (η Q) ^ 2 +
        (1 + 1 / δ) * (c + Λ1 ^ 2 + Λ2 ^ 2) * E := by
    rw [hηU]
    calc
      _ ≤ ((1 + δ) * (∑ s, mass s) + (1 + 1 / δ) * c * E) +
          ((1 + δ) * ((∑ q ∈ M.toRightᶜ, spaceQ q) +
            (1 / 2 : ℝ) * (∑ q ∈ M.toRight, spaceQ q)) +
            (1 + 1 / δ) * (Λ1 ^ 2 + Λ2 ^ 2) * E) :=
        add_le_add htime' hspace
      _ = (1 + δ) * ((∑ s, mass s) +
          ((∑ q ∈ M.toRightᶜ, spaceQ q) +
            (1 / 2 : ℝ) * (∑ q ∈ M.toRight, spaceQ q))) +
          (1 + 1 / δ) * (c + Λ1 ^ 2 + Λ2 ^ 2) * E := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using add_le_add
          (mul_le_mul_of_nonneg_left hfixed hδcoef) le_rfl
  change (η U) ^ 2 ≤ a * (η Q) ^ 2 +
    (1 + 4 / θ.val) * (c + Λ1 ^ 2 + Λ2 ^ 2) * E
  have hfactor : 1 / δ = 4 / θ.val := by dsimp [δ]; ring
  simpa only [a,δ,hfactor,mul_assoc] using hcombined

end SpaceTimeOptimality.Optimality
