module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchOverlayEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFiniteSearchWeightInternal

/-! A finite search charge uses a subset of the physical fine-slab
integrals on each leaf and is bounded by the full spatial price. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0 < d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)



/-- A retained or omitted physical cell contributes at most its full
time integral. Only the actual internal-node support is charged. -/
theorem oneDimFiniteSearchWeight_le_cellPrice_internal (F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k) (f : Lp (SpatialL2 n₁ Ω) 2 μT)
  (C : TimePartition T) (i : Fin C.slabCount) (c : SpatialInterval) :
    (oneDimFiniteSearchWeightInternal F (C.cut i.castSucc,C.cut i.succ)
      (oneDimPhysicalSearchWeightInternal F p k u f) c : ℝ) ≤
    ∫ t in C.slab i,oneDimSearchCellDensityInternal domain p (oneDimSearchGlobalGradientInternal (u.val.val t)) (f t) c := by
  classical
  let I := (C.cut i.castSucc,C.cut i.succ)
  let A := oneDimFiniteSearchWeightSupportInternal F I c
  let g (t : ℝ) := oneDimSearchCellDensityInternal domain p (oneDimSearchGlobalGradientInternal (u.val.val t)) (f t) c
  have hμ (P : TimePartition T) (j) : volume.restrict (P.slab j)≤μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P j]
    exact heatTimeSlabMeasure_le_global_internal T P j
  have hg (P : TimePartition T) (j) : IntegrableOn g (P.slab j) :=
    (oneDimSearchCellDensity_integrable_internal p u.val.val f c).mono_measure (hμ P j)
  have hscore : (oneDimFiniteSearchWeightInternal F I (oneDimPhysicalSearchWeightInternal F p k u f) c : ℝ)=
      ∑ j∈A,∫ t in F.time.slab j,g t := by
    unfold oneDimFiniteSearchWeightInternal
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact (oneDimSearchCellDensity_integral_eq_physicalSearchWeight_internal p f F k u j c
      (oneDimFiniteSearchWeightSupport_cell_subset_domain F I c j hj)).symm
  change (oneDimFiniteSearchWeightInternal F I (oneDimPhysicalSearchWeightInternal F p k u f) c : ℝ)≤∫ t in C.slab i,g t
  rw [hscore,← integral_biUnion_finset A (s:=F.time.slab) (fun _ _ => measurableSet_Ioc)
    (fun j _ l _ hne => F.time.slabs_disjoint j l hne) (fun j _ => hg F.time j)]
  apply setIntegral_mono_set (hg C i) (Filter.Eventually.of_forall fun t => oneDimSearchCellDensity_nonneg_internal p _ _ c)
  apply Filter.Eventually.of_forall
  intro t ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp ht
  obtain ⟨hA,hj⟩ := mem_iUnion.mp hj
  exact ((mem_oneDimFiniteSearchWeightSupportInternal F I c j).mp hA).1 hj

/-- The implemented finite Binev leaf error is bounded by the true
physical price on the same forest and the same coarse time slab. -/
theorem oneDimFiniteSearchLeafSum_le_forestPrice_internal (F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k) (f : Lp (SpatialL2 n₁ Ω) 2 μT)
  (C : TimePartition T) (i : Fin C.slabCount) (M : OneDimForestMesh domain roots) :
    (oneDimFiniteSearchLeafSumInternal F (C.cut i.castSucc,C.cut i.succ)
      (oneDimPhysicalSearchWeightInternal F p k u f) M : ℝ)≤oneDimSearchForestPriceInternal p u.val.val f (C.slab i) M := by
  classical
  let d (c : SpatialInterval) (t : ℝ) := oneDimSearchCellDensityInternal domain p
    (oneDimSearchGlobalGradientInternal (u.val.val t)) (f t) c
  have hμ : volume.restrict (C.slab i)≤μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T C i]
    exact heatTimeSlabMeasure_le_global_internal T C i
  unfold oneDimFiniteSearchLeafSumInternal
  rw [NNReal.coe_sum]
  change _ ≤ ∫ t in C.slab i,∑ c∈M.cells.toFinset,d c t
  rw [integral_finsetSum (f:=d) _ (fun c _ => (oneDimSearchCellDensity_integrable_internal p u.val.val f c).mono_measure hμ)]
  exact Finset.sum_le_sum fun c _ => oneDimFiniteSearchWeight_le_cellPrice_internal F p k u f C i c

end SpaceTimeOptimality.Optimality
