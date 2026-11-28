module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelFixedTrialBulkContractionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSpatialEstimatorDifferenceInternal

/-! Recomputed full estimator recurrence on an actual marked interval successor.
The remaining spatial perturbation is exactly the zero-load difference estimator. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem squared_perturbation {x y z δ : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hδ : 0<δ)
    (h : |Real.sqrt x-Real.sqrt y| ≤ z) :
    x ≤ (1+δ)*y + (1+1/δ)*z^2 := by
  have hsum : Real.sqrt x ≤ Real.sqrt y+z := by linarith only [le_abs_self (Real.sqrt x-Real.sqrt y),h]
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg x) (add_nonneg (Real.sqrt_nonneg y) hz)).mpr hsum
  rw [Real.sq_sqrt hx] at hs
  have young (a b : ℝ) : (a+b)^2 ≤ (1+δ)*a^2+(1+1/δ)*b^2 := by
    apply (mul_le_mul_iff_of_pos_left hδ).mp
    have hid : δ*((1+δ)*a^2+(1+1/δ)*b^2)-δ*(a+b)^2 = (δ*a-b)^2 := by
      field_simp
      <;> ring
    linarith only [hid,sq_nonneg (δ*a-b)]
  exact hs.trans (by simpa only [Real.sq_sqrt hy] using young (Real.sqrt y) z)

/-- A concrete Young parameter leaves a uniform strict reduction on the old
estimator for every legal bulk fraction, including θ=1. -/
theorem oneDimModel_bulkRecurrenceCoefficient_internal (θ : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    0 < (1+θ/4)*(1-θ/2) ∧ (1+θ/4)*(1-θ/2) < 1 := by
  constructor
  · exact mul_pos (by linarith) (by linarith)
  · nlinarith only [hθ,sq_nonneg θ]

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
  (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
  (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P load)

/-- For every legal pooled mark the full estimator of the recomputed solution
has the contracted old energy plus the measured temporal and spatial changes.
The fine-mesh difference trial and its zero-load spatial field are constructed. -/
theorem oneDimModel_nestedStep_recomputed_recurrence_internal
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP A load u₀ hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP A load u₀
    ∃ U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P,
      Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val-(sol Q).val.val ∧
        ∀ δ : ℝ, 0 < δ →
          (η U)^2 ≤ (1+δ)*((1-θ.val/2)*(η Q)^2) + (1+1/δ)*
            ((Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * Real.sqrt (∫ t in Ioc 0 tEnd.val,
              oneDimTrialGradientChangeDensityInternal domain roots tEnd p k Q.val U.val (sol Q) (sol U) t))^2 +
              ∑ q : U.val.PrismTag, oneDimRadauPrismTagSqInternal U.val p k e 0 q) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro η sol
  obtain ⟨U,hout,href,hne,v,d,w,hv,hfield,hfix⟩ := oneDimModel_nestedStep_fixedTrial_bulk_contraction_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload θ M hpos hm
  obtain ⟨e,he,hx⟩ := oneDimRadauSpatialIndicator_differenceTrial_internal U.val p k (sol U) v load
  change v.val.val = (sol Q).val.val at hv
  refine ⟨U,hout,href,hne,e,he.trans (congrArg ((sol U).val.val-·) hv),?_⟩
  intro δ hδ
  let B : Finset (Fin U.val.time.slabCount) := Finset.univ
  let S : Finset U.val.PrismTag := Finset.univ
  let time := fun s => (oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL P hP U load u₀ hload s).val
  let mass := fun s : Fin U.val.time.slabCount => ‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
    (U.val.time.cut_strictMono s.castSucc_lt_succ) (w s)
  let space := fun z l => oneDimRadauPrismTagSqInternal U.val p k z l
  obtain ⟨d',w',hfield',ht⟩ := oneDimRadauModelTimeIndicator_perturbationOnPatch_sharp_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q U load u₀ hload href B
  have hD (s : B) := oneDimFixedTrialSlabGradientDefect_unique_internal domain roots tEnd Q.val p k (sol Q) U.val s.val
    (hfield' s).1 (hfield s.val).1
  have hW (s : B) := (oneDimLoadDerivative_existsUnique_on_reachable_slab domain roots tEnd k P U.val U.property.1 load
    ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots tEnd P load).mpr hload) s.val).unique (hfield' s).2 (hfield s.val).2
  simp_rw [hD,hW] at ht
  have hregion : (⋃ s : B, U.val.time.slab s.val) = Ioc 0 tEnd.val := by
    rw [← U.val.time.iUnion_slab_eq_Ioc]
    ext t
    simp [B]
  let err := Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * Real.sqrt (∫ t in Ioc 0 tEnd.val,
    oneDimTrialGradientChangeDensityInternal domain roots tEnd p k Q.val U.val (sol Q) (sol U) t)
  change |Real.sqrt (∑ s : B, time s.val)-Real.sqrt (∑ s : B, mass s.val)| ≤ _ at ht
  rw [hregion] at ht
  have ht' : |Real.sqrt (∑ s, time s)-Real.sqrt (∑ s, mass s)| ≤ err := by simpa only [B,Finset.sum_coe_sort] using ht
  have hx' : |Real.sqrt (∑ q, space (sol U) load q) - Real.sqrt (∑ q, space v load q)| ≤ Real.sqrt (∑ q, space e 0 q) := by
    have hpatch := hx S
    change |Real.sqrt (∑ q : S, space (sol U) load q.val) - Real.sqrt (∑ q : S, space v load q.val)| ≤ Real.sqrt (∑ q : S, space e 0 q.val) at hpatch
    simpa only [S,Finset.sum_coe_sort] using hpatch
  have hspace (z l) : 0 ≤ ∑ q, space z l q := Finset.sum_nonneg fun q _ => NNReal.coe_nonneg _
  have htime := squared_perturbation (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (Finset.sum_nonneg fun s _ =>
    add_nonneg (sq_nonneg _) (heatSlabDataOscillationInternal_nonneg ..)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ ht'
  have hs := squared_perturbation (hspace _ _) (hspace _ _) (Real.sqrt_nonneg _) hδ hx'
  rw [Real.sq_sqrt (hspace e 0)] at hs
  have hsum : (η U)^2 = (∑ s, time s)+(∑ q, space (sol U) load q) := by
    rw [Fintype.sum_sigma]
    exact oneDimRadauModelEstimatorInternal_sq domain roots tEnd p k Cgrad CrCFL P hP U load u₀ hload
  change (∑ s, mass s) + (∑ q, space v load q) ≤ (1-θ.val/2)*(η Q)^2 at hfix
  rw [hsum]
  change _ ≤ (1+δ)*((1-θ.val/2)*(η Q)^2) + (1+1/δ)*(err^2+∑ q, space e 0 q)
  calc
    _ ≤ _ := add_le_add htime hs
    _ = (1+δ)*((∑ s, mass s)+(∑ q, space v load q)) + (1+1/δ)*(err^2+∑ q, space e 0 q) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hfix (show 0 ≤ 1+δ by linarith only [hδ])) le_rfl

end SpaceTimeOptimality.Optimality
