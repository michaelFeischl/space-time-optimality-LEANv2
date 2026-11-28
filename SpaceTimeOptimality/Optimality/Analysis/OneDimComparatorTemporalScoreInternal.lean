module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalTimePathPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimUniformCitedGalerkinDistanceInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimFinePathTimePriceInternal

/-! The forward comparison of the temporal score in gen:temporal-score
using reliability precisely at the two computed solutions. -/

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

/-- The fine field is evaluated on the competitor's physical slabs.
The competitor can have independently generated time and spatial meshes. -/
theorem oneDimComparator_temporalScore_of_reliability_internal (R : ℝ) (hR : 0≤R) (F Q : Mesh)
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P.time Q.val.time C)
    (x : SpatialH10 n₁ Ω) (hx : x∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₁ Ω T P.time f)
    (hF : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R F x f hf)
    (hQ : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R Q x f hf) (β : NNReal) :
    let u (M : Mesh) := oneDimRadauSolution domain roots T p k Cg Cr P hP M f x.value.val
    let η (M : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f x.value.val hf
    let score := Q.val.time.tilingPrice (oneDimPracticalInitialPriceInternal hC (u F).val.val f hf x)
      (fun I => (oneDimPracticalTimeNodeInternal hC (u F).val.val f hf I).2) (fun _ => 0)
      (oneDimPracticalInterfacePriceInternal hC (u F).val.val f hf) (fun _ => 0) β
    (score:ℝ)≤(3+2*R^2*(2+8*((k.val:ℝ)+1)^2))*(η F+η Q)^2 := by
  intro u η score
  let z (M : Mesh) := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f x.value.val
  let d := z F-z Q
  let D := Lp (SpatialH10Dual n₁ Ω) 2 μT
  let V := Lp (SpatialH10 n₁ Ω) 2 μT
  have hs (M : Mesh) : (z M).fst.snd=(u M).val.val :=
    oneDimRadauTrialAmbientX_value_internal domain roots T M.val p k (u M)
  have low : ‖d.fst.snd‖≤‖d‖ := (WithLp.norm_snd_le (p:=2) (α:=D) (β:=V) d.fst).trans
    (WithLp.norm_fst_le (p:=2) (α:=WithLp 2 (D × V)) (β:=SpatialL2 n₁ Ω) d)
  change ‖(z F).fst.snd-(z Q).fst.snd‖≤‖z F-z Q‖ at low
  rw [hs F,hs Q] at low
  have hg := low.trans (oneDimSelectedGalerkin_distance_of_reliability_internal P p k Cg Cr hP R hR F Q x hx f hf hF hQ)
  change _≤Real.sqrt 2*R*(η F+η Q) at hg
  have hg2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hg2
  have hη (M : Mesh) : 0≤η M := Real.sqrt_nonneg _
  have hq := pow_le_pow_left₀ (hη Q) (le_add_of_nonneg_left (hη F) : η Q ≤ η F+η Q) 2
  have hself := oneDimFinePath_temporalPrice_le_estimator_internal P p k Cg Cr hP Q hC x hx f hf β
  have hnode (i : Fin Q.val.time.slabCount) : (Q.val.time.cut i.castSucc,Q.val.time.cut i.succ)∈C :=
    hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have ht := oneDimPracticalTimePath_perturbation_internal hC Q.val.time hnode (u F).val.val (u Q).val.val f hf x β
  let A := 2+8*((k.val:ℝ)+1)^2
  have hA : 0≤A := by dsimp [A]; positivity
  let qs := Q.val.time.tilingPrice (oneDimPracticalInitialPriceInternal hC (u Q).val.val f hf x)
    (fun I => (oneDimPracticalTimeNodeInternal hC (u Q).val.val f hf I).2) (fun _ => 0)
    (oneDimPracticalInterfacePriceInternal hC (u Q).val.val f hf) (fun _ => 0) β
  change (score:ℝ)≤3*(qs:ℝ)+A*‖(u F).val.val-(u Q).val.val‖^2 at ht
  change (qs:ℝ)≤η Q^2 at hself
  change _≤(3+2*R^2*A)*(η F+η Q)^2
  nlinarith only [ht,hself,hq,mul_le_mul_of_nonneg_left hg2 hA]

end SpaceTimeOptimality.Optimality
