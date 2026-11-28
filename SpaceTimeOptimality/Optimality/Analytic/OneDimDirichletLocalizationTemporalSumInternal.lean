module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationTemporalIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationSlabPriceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1CharacterizationInternal

/-! The total temporal estimator of the constructed overlay trial,
with the same original load and physical core prices on every slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "H" => SpatialVectorL2 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- Sum the actual temporal indicators over the entire constructed
overlay. The load derivative at every slab is derived from the
initial-slab hypothesis and physical containment. -/
theorem OneDimSpaceTimeMesh.dirichletOverlay_temporalSum_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (C : ℝ) (hC : 0≤C) (hs : ∀ i (z : V),‖oneDimSpatialH10Projection D roots p (M.spatial i) z‖≤C*‖z‖)
    (w z : Lp V 2 μT) (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT) (I₀ : TimePartition T)
    (hload : HeatModelLoadHasInitialH1 n₁ D.openDomain T I₀ f)
    (hI : ∀ i : Fin M.time.slabCount,∃ j : Fin I₀.slabCount,I₀.cut j.castSucc≤M.time.cut i.castSucc ∧ M.time.cut i.succ≤I₀.cut j.succ)
    (W : Fin M.time.slabCount → PolynomialModule ℝ V) (hW : ∀ i n,k.val<n → (W i).coeff n=0)
    (hw : ∀ i,⇑w=ᵐ[volume.restrict (M.time.slab i)] fun t => PolynomialModule.eval t (W i))
    (u : OneDimRadauTrialGlobalLpIntersection D roots T M.neighborOverlayInternal p k)
    (hu : ∀ i t,t∈M.time.slab i → ∀ ht : t∈Icc 0 T.val,
      oneDimRadauTrialContinuousRepresentative D roots T M.neighborOverlayInternal p k u ⟨t,ht⟩=
        PolynomialModule.eval t (M.dirichletCorrectedPolynomialInternal p i (W i))) :
    letI : InnerProductSpace ℝ (SpatialH10Dual n₁ D.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual n₁ D.openDomain) := by unfold SpatialH10Dual; infer_instance
    let G := (oneDimGradientCLM_internal D).toLinearMap
    let δ := fun i : Fin M.time.slabCount => M.time.radauPolynomialDefectLpInternal i (k.val-2) (PolynomialModule.map ℝ G (W i))
    let K := Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1))
    ∃ (d : (i : Fin M.time.slabCount) → Lp H 2 (volume.restrict (M.time.slab i)))
      (g : (i : Fin M.time.slabCount) → Lp (SpatialH10Dual n₁ D.openDomain) 2 (volume.restrict (Ioo (M.time.cut i.castSucc) (M.time.cut i.succ)))),
      let osc := fun i : Fin M.time.slabCount => heatSlabDataOscillationInternal (k.val-2) _ _ (M.time.cut_strictMono i.castSucc_lt_succ) (g i)
      (∀ i,OneDimTrialSlabGradientDefectInternal D roots T M.neighborOverlayInternal p k u i (d i)) ∧
      (∀ i,HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal n₁ D.openDomain (f t))
        (M.time.cut i.castSucc) (M.time.cut i.succ) (g i)) ∧
      (∑ i : Fin M.time.slabCount,(‖d i‖^2+osc i)) ≤ 2*(∑ i : Fin M.time.slabCount,(‖δ i‖^2+osc i))+
        (2*K^2*(2*(1+C)^2))*(‖w-z‖^2+∑ i,oneDimSearchForestPriceInternal p z f (M.time.slab i) (M.spatial i)) := by
  letI : InnerProductSpace ℝ (SpatialH10Dual n₁ D.openDomain) := spatialH10DualRieszInnerInternal _ _
  letI : CompleteSpace (SpatialH10Dual n₁ D.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro G δ K
  have hd := oneDimTrialSlabGradientDefect_existsUnique_internal D roots T M.neighborOverlayInternal p k u
  have hg (i : Fin M.time.slabCount) : ∃! g,HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal n₁ D.openDomain (f t))
      (M.time.cut i.castSucc) (M.time.cut i.succ) g := by
    obtain ⟨j,ha,hb⟩ := hI i
    exact HeatModelLoadHasInitialH1.existsUnique_derivative_on_subinterval _ _ _ _ _ hload j ha (M.time.cut_strictMono i.castSucc_lt_succ) hb
  let d := fun i => (hd i).choose
  let g := fun i => (hg i).choose
  refine ⟨d,g,?_⟩
  intro osc
  refine ⟨fun i => (hd i).choose_spec.1,fun i => (hg i).choose_spec.1,?_⟩
  let E := fun i => ∫ t in M.time.slab i,‖w t-oneDimSpatialH10Projection D roots p (M.spatial i) (w t)‖^2
  have bound (i : Fin M.time.slabCount) : ‖d i‖^2+osc i ≤ 2*(‖δ i‖^2+osc i)+2*K^2*E i := by
    let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
    let A := PolynomialModule.map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) (W i)
    let hab := M.time.cut_strictMono i.castSucc_lt_succ
    have hE : ‖heatPolynomialModule_evalLp_Ioc_internal _ _ hab A‖^2=E i := by
      rw [oneDimDirichletPolynomial_evalLp_sq_internal,intervalIntegral.integral_of_le hab.le]
      apply integral_congr_ae
      filter_upwards [hw i] with t ht
      rw [ht,show PolynomialModule.eval t A=_ from PolynomialModule.eval_map ℝ _ (W i) t]
      rfl
    have h := (M.dirichletOverlay_temporalIndicator_internal p k i (W i) (hW i) u (hu i) (d i) (hd i).choose_spec.1
      (osc i) (heatSlabDataOscillationInternal_nonneg ..)).2
    apply h.trans_eq
    change _+2*(K*‖heatPolynomialModule_evalLp_Ioc_internal _ _ hab A‖)^2=_+2*K^2*E i
    rw [mul_pow,hE,mul_assoc]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  have split : (∑ i : Fin M.time.slabCount,(2*(‖δ i‖^2+osc i)+2*K^2*E i))=
      2*(∑ i : Fin M.time.slabCount,(‖δ i‖^2+osc i))+2*K^2*(∑ i,E i) := by
    rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  rw [split] at hsum
  have hprice := oneDimDirichletProjector_slabPrice_internal M.time M.spatial p C hC hs w z f
  exact hsum.trans (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left hprice (show 0≤2*K^2 by positivity)).trans_eq (mul_assoc _ _ _).symm))

end SpaceTimeOptimality.Optimality
