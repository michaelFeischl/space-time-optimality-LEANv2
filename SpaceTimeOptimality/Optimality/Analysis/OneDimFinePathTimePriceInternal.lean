module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFineLocalTimePriceInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingPriceInternal

/-! All purely temporal terms of the actual fine-path price are bounded
by the squared recomputed estimator on the fine mesh. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

theorem oneDimFinePath_temporalPrice_le_estimator_internal (F : Mesh)
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
    (x : SpatialH10 n₁ Ω) (hx : x∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₁ Ω T P.time f) (β : NNReal) :
    let u := oneDimRadauSolution domain roots T p k Cg Cr P hP F f x.value.val
    let start := oneDimPracticalInitialPriceInternal hC u.val.val f hf x
    let time := fun z => (oneDimPracticalTimeNodeInternal hC u.val.val f hf z).2
    let jump := oneDimPracticalInterfacePriceInternal hC u.val.val f hf
    let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP F f x.value.val hf
    (F.val.time.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β : ℝ)≤η^2 := by
  intro u start time jump η
  have htrace := oneDimRadauCollocationEquation_initialTrace_of_reachable domain roots T P F.val p k f x.value.val u
    F.property.1 ⟨x,hx,rfl⟩ ((oneDimRadauSolution_iff domain roots T p k Cg Cr P hP F f x.value.val u).mpr rfl)
  have hv : oneDimRadauTrialContinuousRepresentative domain roots T F.val p k u ⟨0,le_rfl,T.property.le⟩=x := by
    apply spatialH10ValueContinuousInternal_injective n₁ Ω
    rw [spatialH10ValueContinuousInternal_apply,spatialH10ValueContinuousInternal_apply]
    unfold oneDimRadauTrialInitialHTrace at htrace
    exact htrace
  have he := F.val.time.tilingPrice_temporal_eq_sum_internal start time jump β
    (oneDimPracticalInitialPrice_fineSlab_zero_internal F.val p k hC u f hf x hv)
    (oneDimPracticalInterfacePrice_fineSlab_zero_internal F.val p k hC u f hf)
  rw [he,NNReal.coe_sum,show η^2=_ from oneDimRadauModelEstimatorInternal_sq domain roots T p k Cg Cr P hP F f x.value.val hf]
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _))
  apply Finset.sum_le_sum
  intro i _
  exact_mod_cast oneDimPracticalTimeNode_fineSlab_le_indicator_internal P p k Cg Cr hP F hC f hf x.value.val i

end SpaceTimeOptimality.Optimality
