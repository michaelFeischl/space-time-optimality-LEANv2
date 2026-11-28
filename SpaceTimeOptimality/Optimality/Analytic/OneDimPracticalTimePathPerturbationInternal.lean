module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalEndpointPricesComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalTimeLocalComparisonInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingTemporalPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal

/-! The whole temporal score on a physical path is stable under
perturbations of the global field in the energy-space Bochner norm. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F : TimePartition T} {k : {q : ℕ // 2≤q}} {C : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- Both field inputs may be arbitrary. The constant uses only the fixed
time degree. All endpoint mismatches use the physical catalog moments. -/
theorem oneDimPracticalTimePath_perturbation_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C) (A : TimePartition T)
    (hA : ∀ i : Fin A.slabCount,(A.cut i.castSucc,A.cut i.succ)∈C)
    (u v : Lp V 2 μT) (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT)
    (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f) (x : V) (β : NNReal) :
    let score := fun w => A.tilingPrice (oneDimPracticalInitialPriceInternal hC w f hf x)
      (fun I => (oneDimPracticalTimeNodeInternal hC w f hf I).2) (fun _ => 0)
      (oneDimPracticalInterfacePriceInternal hC w f hf) (fun _ => 0) β
    (score u:ℝ)≤3*(score v:ℝ)+(2+8*((k.val:ℝ)+1)^2)*‖u-v‖^2 := by
  intro score
  let E := fun i : Fin A.slabCount => ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ), ‖u t-v t‖^2
  have hμ i : volume.restrict (A.slab i)≤μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T A i]
    exact heatTimeSlabMeasure_le_global_internal T A i
  have he : (∑ i,E i)=‖u-v‖^2 := by
    refine Eq.trans ?_ (A.sum_slab_energy_of_ae_internal (u-v) (fun _ t => u t-v t)
      (fun i => (Lp.coeFn_sub u v).filter_mono (ae_mono (hμ i))))
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le (A.cut_strictMono i.castSucc_lt_succ).le,integral_Ioc_eq_integral_Ioo]
  rw [← he]
  apply A.temporalPrice_perturbation_internal _ _ _ _ _ _ β _ (sq_nonneg _) E (fun i => integral_nonneg fun _ => sq_nonneg _)
  · let i : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
    have h0 : A.cut i.castSucc=0 := A.cut_zero
    have hI := hA i
    rw [h0] at hI
    change
      (oneDimPracticalInitialPriceInternal hC u f hf x (A.cut i.castSucc,A.cut i.succ):ℝ)≤
      2*(oneDimPracticalInitialPriceInternal hC v f hf x (A.cut i.castSucc,A.cut i.succ):ℝ)+
      2*((k.val:ℝ)+1)^2*E i
    dsimp only [E]
    rw [h0]
    exact oneDimPracticalInitialPrice_comparison_internal hC u v f hf x _ hI
  · intro i
    linarith only [oneDimPracticalTimeNode_localComparison_internal hC u v f hf _ _ (hA i)]
  · intro i j hij
    have hecut : A.cut j.castSucc=A.cut i.succ := by
      unfold TimePartition.successor at hij
      split at hij
      · cases hij
        rfl
      · contradiction
    have hj := hA j
    rw [hecut] at hj
    dsimp only [E]
    rw [hecut]
    exact oneDimPracticalInterfacePrice_comparison_internal hC u v f hf _ _ _ (hA i) hj

end SpaceTimeOptimality.Optimality
