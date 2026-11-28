module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestStageCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauZeroTraceBijectionClaim
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestRHSImageClaim

/-! The right-Radau image and zero-trace bijection of the Radau companion paper, with the model's actual trial, test and right endpoint spaces. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "TestR" => OneDimRadauTestRHS domain roots T Q p k

/-- Every genuine discontinuous test is realized exactly once by a zero
initial H-trace, globally continuous Radau trial. -/
theorem oneDimRadauTest_existsUnique_homogeneous_preimage_internal (d : TestR) :
    ∃! u : {v : Trial // oneDimRadauTrialInitialHTrace domain roots T Q p k v=0},
      oneDimTrialRadauImageInternal Q p k u.val=d.val := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  obtain ⟨v,hv,huniq⟩ := oneDimRadauTrial_existsUnique_of_global_stages_internal Q p k (oneDimRadauTestStagesInternal Q p k d)
  refine ⟨⟨v,hv.1⟩,(oneDimTrialRadauImage_eq_iff_stages_internal Q p k v d).mpr hv.2,?_⟩
  intro w hw
  exact Subtype.ext (huniq w.val ⟨w.property,(oneDimTrialRadauImage_eq_iff_stages_internal Q p k w.val d).mp hw⟩)

/-- Discharge the exact source claim on the generated-admissible comparison
mesh, specializing the stronger proof on every interval mesh. -/
theorem oneDimRadauZeroTraceBijectionClaim_proof_internal
    (Cgrad : {c : ℝ // 1≤c}) (CrCFL : {c : ℝ // 0<c})
    (hQ : Q.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cgrad CrCFL Q) :
    OneDimRadauZeroTraceBijectionClaim domain roots T k p Cgrad CrCFL Q hQ M := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  constructor
  · intro u
    obtain ⟨d,hd⟩ := oneDimTrialRadauImage_mem_test_internal M.val p k u.val
    exact ⟨d,hd,fun d' hd' => Subtype.ext (hd'.trans hd.symm)⟩
  · exact oneDimRadauTest_existsUnique_homogeneous_preimage_internal M.val p k

/-- The genuine test RHS is precisely the image of the full continuous
trial space, without prescribing the incoming trace on the image side. -/
theorem oneDimRadauTestRHSImageClaim_proof_internal
    (Cgrad : {c : ℝ // 1≤c}) (CrCFL : {c : ℝ // 0<c})
    (hQ : Q.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cgrad CrCFL Q) :
    OneDimRadauTestRHSImageClaim domain roots T k p Cgrad CrCFL Q hQ M := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro w
  constructor
  · rintro ⟨u,f,hf,he⟩
    have hre := (oneDimRadauTrialContinuousRepresentative_iff domain roots T M.val p k u f).mpr hf
    subst f
    obtain ⟨d,hd⟩ := oneDimTrialRadauImage_mem_test_internal M.val p k u
    exact ⟨d,hd.trans he.symm⟩
  · rintro ⟨d,hd⟩
    obtain ⟨u,hu,_⟩ := oneDimRadauTest_existsUnique_homogeneous_preimage_internal M.val p k d
    let f := oneDimRadauTrialContinuousRepresentative domain roots T M.val p k u.val
    exact ⟨u.val,f,(oneDimRadauTrialContinuousRepresentative_iff domain roots T M.val p k u.val f).mp rfl,hd.symm.trans hu.symm⟩

end SpaceTimeOptimality.Optimality
