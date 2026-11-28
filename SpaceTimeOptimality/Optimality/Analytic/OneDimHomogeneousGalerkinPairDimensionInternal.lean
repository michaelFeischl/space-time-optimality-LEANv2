module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestPolynomialStageEquivInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceEquivInternal

/-! The actual homogeneous heat trial and the conforming alternate Radau
test form a square finite-dimensional pair on any interval mesh. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
local notation "S" => oneDimConformingFESpaceSubmodule domain roots p

/-- The linear equivalence uses the same ordinary and reduced spatial stages
on the trial side and in the polynomial input for the alternate test. -/
noncomputable def oneDimHomogeneousTrialAlternateTestEquivInternal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    (oneDimHomogeneousGraphTrialInternal Q p k) ≃ₗ[ℝ] ↥(Q.time.radauAdjointTestSpaceInternal (k.val-2)
      (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i))) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  exact (oneDimGraphTrialTestPolynomialEquivInternal Q p k).trans
    (Q.time.radauAdjointTestFamilyEquivInternal (k.val-2) (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i)))

theorem oneDimHomogeneousGalerkinPair_finite_same_finrank_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let W := oneDimHomogeneousGraphTrialInternal Q p k
    let D := Q.time.radauAdjointTestSpaceInternal (k.val-2) (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i))
    FiniteDimensional ℝ W ∧ FiniteDimensional ℝ D ∧ Module.finrank ℝ W = Module.finrank ℝ D := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro W D
  letI : FiniteDimensional ℝ W := (oneDimHomogeneousGraphTrial_finiteDimensional_internal Q p k).1
  let e := oneDimHomogeneousTrialAlternateTestEquivInternal Q p k
  exact ⟨inferInstance,e.finiteDimensional,e.finrank_eq⟩

end SpaceTimeOptimality.Optimality
