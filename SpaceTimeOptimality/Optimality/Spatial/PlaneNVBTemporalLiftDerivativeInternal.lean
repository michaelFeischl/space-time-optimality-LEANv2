module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover

/-! Physical derivative of the common-space polynomial discrepancy on a coarse time slab. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

private theorem derivative_map_eval {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : V →L[ℝ] H)
    (P : PolynomialModule ℝ V) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (PolynomialModule.map ℝ L.toLinearMap P)) =
      L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal _ t).unique
  have h (x : ℝ) : PolynomialModule.eval x (PolynomialModule.map ℝ L.toLinearMap P) =
      L (PolynomialModule.eval x P) := PolynomialModule.eval_map ℝ L.toLinearMap P x
  rw [funext h]
  exact L.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal P t)

private theorem derivative_eval_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P S : PolynomialModule ℝ V) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P - S)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) -
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal S) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal (P - S) t).unique
  simp only [map_sub]
  exact (heatPolynomialModule_hasDerivAt_eval_internal P t).sub
    (heatPolynomialModule_hasDerivAt_eval_internal S t)

/-- On any coarse slab, the full pivot image of the lifted derivative residual
is the actual fine trial derivative minus the derivative of the mapped
coarse polynomial. The two local identities are supplied by the temporal lift. -/
theorem PlaneNVBSpaceTimeMeshV2.temporalLift_derivative_eq_internal
    (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (P : F.trialStageInternal p k)
    (S : Submodule ℝ V₂) (U : Fin F.time.slabCount → PolynomialModule ℝ S)
    (hU : ∀ q, PolynomialModule.map ℝ S.subtype (U q) = P.val q)
    (I : TimePartition T) (i : Fin I.slabCount) (B : PolynomialModule ℝ S)
    (G : Lp S 2 (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))))
    (hG : ∀ q, ∀ᵐ t ∂volume.restrict (F.time.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
      G t = PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q - B))) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let dv : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) :=
      (F.trialStageAmbientInternal p k P).2.val.2.val.2
    let BD := PolynomialModule.map ℝ J.toLinearMap (PolynomialModule.map ℝ S.subtype B)
    ∀ᵐ t ∂volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ)),
      J (G t).val = dv t - PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal BD) := by
  intro J dv BD
  let K := Ioo (I.cut i.castSucc) (I.cut i.succ)
  have cover : (⋃ q, F.time.slab q ∩ K) = K := by
    rw [← iUnion_inter, F.time.iUnion_slab_eq_Ioc]
    apply inter_eq_right.mpr
    intro t ht
    exact ⟨(I.cut_zero ▸ I.cut_strictMono.monotone (Fin.zero_le i.castSucc)).trans_lt ht.1,
      ht.2.le.trans (I.cut_last ▸ I.cut_strictMono.monotone (Fin.le_last i.succ))⟩
  change ∀ᵐ t ∂volume.restrict K, _
  rw [← cover]
  apply (ae_restrict_iUnion_iff _ _).2
  intro q
  have hd := (F.trialStage_ambient_existsUnique_internal p k P).choose_spec.1.2.2 q
  have hμ : volume.restrict (F.time.slab q ∩ K) ≤ volume.restrict (F.time.slab q) :=
    Measure.restrict_mono_set volume inter_subset_left
  filter_upwards [hG q,hd.filter_mono (ae_mono hμ)] with t hg hdv
  change dv t = J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val q))) at hdv
  rw [hg,hdv,←hU q,derivative_eval_sub]
  have hU' := derivative_map_eval S.subtypeL (U q) t
  have hB' := derivative_map_eval S.subtypeL B t
  have hJ := derivative_map_eval J (PolynomialModule.map ℝ S.subtype B) t
  change _ = J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal
    (PolynomialModule.map ℝ S.subtypeL.toLinearMap (U q)))) -
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal
      (PolynomialModule.map ℝ J.toLinearMap (PolynomialModule.map ℝ S.subtype B)))
  rw [hU', hJ]
  change _ = _ - J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal
    (PolynomialModule.map ℝ S.subtypeL.toLinearMap B)))
  rw [hB']
  exact map_sub J _ _

end SpaceTimeOptimality.Optimality
