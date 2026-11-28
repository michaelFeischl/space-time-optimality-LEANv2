module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDerivativeOnRefinedSlabsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerPrimitiveIBPInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatZeroWeakDerivativeConstantInternal

/-! Distributional and integral characterizations of the initial-slab load
regularity in the heat model, for arbitrary physical left endpoints. -/

public section

open MeasureTheory Set TopologicalSpace
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- A square-integrable function on a bounded physical interval has the given
Bochner weak derivative exactly when it has the corresponding FTC representative. -/
theorem hasSlabLoadDerivative_iff_weak_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {v : ℝ → E} (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (g : Lp E 2 (volume.restrict (Ioo a b))) :
    HasSlabLoadDerivativeInternal v a b g ↔
      ∀ φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
        (∫ t : ℝ, deriv φ t • v t ∂(volume.restrict (Ioo a b))) =
          -(∫ t : ℝ, φ t • g t ∂(volume.restrict (Ioo a b))) := by
  let μ := volume.restrict (Ioo a b)
  constructor
  · rintro ⟨F, _, hF, hinc⟩ φ
    have h := heatReflectedPrimitive_compactTestIBP_internal a b hab g F
      (hinc a ⟨le_rfl, hab.le⟩) φ
    rw [h, neg_neg]
    apply integral_congr_ae
    filter_upwards [hF] with t ht
    rw [ht]
  · intro hweak
    let F : ℝ → E := fun t => ∫ x in a..t, (g x : E)
    have hi : IntervalIntegrable (g : ℝ → E) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp g).integrable (by norm_num))
    have hFc : ContinuousOn F (Icc a b) := by
      simpa only [F, uIcc_of_le hab.le] using
        intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    have hFi : Integrable F μ := hFc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hvi : Integrable v μ := hv.integrable (by norm_num)
    have hz (φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
        (∫ t, deriv φ t • (v t - F t) ∂μ) = 0 := by
      have hc := φ.contDiff.continuous_deriv (by simp)
      have hs := φ.hasCompactSupport.deriv
      have hvφ := hvi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hs
      have hFφ := hFi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hs
      have heq : (∫ t, deriv φ t • v t ∂μ) = ∫ t, deriv φ t • F t ∂μ :=
        (hweak φ).trans (heatBochnerPrimitiveIBPInternal a b hab g φ).symm
      simp_rw [smul_sub]
      rw [integral_sub hvφ hFφ, heq, sub_self]
    obtain ⟨c, hconst⟩ := heatZeroWeakDerivativeConstantInternal a b hab
      (fun t => v t - F t) (hvi.sub hFi) hz
    refine ⟨fun t => c + F t, continuousOn_const.add hFc, ?_, ?_⟩
    · filter_upwards [hconst] with t ht
      exact (sub_eq_iff_eq_add.mp ht).symm
    · intro s hs t ht
      have hsub {x : ℝ} (hx : x ∈ Icc a b) : IntervalIntegrable (g : ℝ → E) volume a x :=
        hi.mono_set (by simpa only [uIcc_of_le hx.1, uIcc_of_le hab.le] using
          (Icc_subset_Icc (show a ≤ a from le_rfl) hx.2))
      simpa only [F, add_sub_add_left_eq_sub] using
        intervalIntegral.integral_interval_sub_left (hsub ht) (hsub hs)

/-- For the actual model load, the weak H¹ condition on every initial slab
is equivalent to the FTC premise consumed by the refined-slab estimator. -/
theorem oneDimLoad_initialSlabRegularity_iff_weak_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd)
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
      unfold SpatialH10Dual
      infer_instance
    let v := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1, by decide⟩ domain.openDomain (load t)
    (∀ j : Fin Q₀.time.slabCount, ∃ g,
      HasSlabLoadDerivativeInternal v (Q₀.time.cut j.castSucc) (Q₀.time.cut j.succ) g) ↔
    ∀ j : Fin Q₀.time.slabCount,
      let a := Q₀.time.cut j.castSucc
      let b := Q₀.time.cut j.succ
      ∃ g : Lp (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo a b)),
        ∀ φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
          (∫ t : ℝ, deriv φ t • v t ∂(volume.restrict (Ioo a b))) =
            -(∫ t : ℝ, φ t • g t ∂(volume.restrict (Ioo a b))) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  letI : CompleteSpace (SpatialH10Dual ⟨1, by decide⟩ domain.openDomain) := by
    unfold SpatialH10Dual
    infer_instance
  intro v
  apply forall_congr'
  intro j
  apply exists_congr
  intro g
  let J := spatialGelfandPivotCLMInternal ⟨1, by decide⟩ domain.openDomain
  have hv := (J.comp_memLp load).mono_measure
    (heatTimeSlabMeasure_le_global_internal tEnd Q₀.time j)
  exact hasSlabLoadDerivative_iff_weak_internal (Q₀.time.cut_strictMono j.castSucc_lt_succ) hv g

end SpaceTimeOptimality.Optimality
