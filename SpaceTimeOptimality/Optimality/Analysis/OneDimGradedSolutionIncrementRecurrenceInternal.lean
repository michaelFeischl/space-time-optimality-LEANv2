module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelGradedEnergyRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHeatErrorEstimatesInternal

/-! The graded successor estimate expressed in differences of the actual
selected heat solutions in the common ambient energy space. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- Every valid graded marked output satisfies the recurrence for the norm
of the very same solver increment that enters physical quasi-orthogonality. -/
theorem oneDimGradedSolutionIncrement_recurrence_internal
    (Q U : Mesh) (f : Lp (SpatialL2 n₁ Ω) 2 μT) (u₀ : SpatialL2 n₁ Ω)
    (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
    (θ : {r : ℝ // 0<r ∧ r≤1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP Q f u₀ hf)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP Q f u₀ hf
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M)
    (hout : Q.val.IsNestedMarkedOutputInternal k Cg Cr M.toLeft M.toRight U.val)
    (hgrade : ∀ i, (U.val.spatial i).IsTwoToOneGraded) :
    let η (A : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP A f u₀ hf
    let u (A : Mesh) := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP A f u₀
    Q.val.Reachable k U.val ∧ (η U)^2 ≤ (1+θ.val/4)*(1-θ.val/2)*(η Q)^2 +
      oneDimGradedEstimatorPerturbationConstantInternal p k Cr θ * ‖u U-u Q‖^2 := by
  intro η u
  obtain ⟨_,_,href,_,e,he,h⟩ := oneDimModel_markedOutput_graded_energy_recurrence_internal
    domain roots T p k Cg Cr P hP Q f u₀ hf θ M hpos hm U hout hgrade
  let A (B : Mesh) := oneDimRadauTrialAmbientX_internal domain roots T B.val p k
  let sol (B : Mesh) := oneDimRadauSolution domain roots T p k Cg Cr P hP B f u₀
  have hval (B : Mesh) (w : OneDimRadauTrialGlobalLpIntersection domain roots T B.val p k) :
      (A B w).val.1 = w.val.val := oneDimRadauTrialAmbientX_value_internal domain roots T B.val p k w
  have hdist := heatAmbientGraphPoint_dist_sq_internal n₁ Ω T (A U (sol U)) (A Q (sol Q)) (A U e)
    ((hval U e).trans (he.trans (congrArg₂ (·-·) (hval U (sol U)).symm (hval Q (sol Q)).symm)))
  change ‖u U-u Q‖^2 = _ at hdist
  refine ⟨href,?_⟩
  rw [hdist]
  exact h

end SpaceTimeOptimality.Optimality
