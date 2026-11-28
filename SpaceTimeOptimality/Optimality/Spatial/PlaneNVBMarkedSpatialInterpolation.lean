module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBDiameterWeightedApproximation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalQuasiInterpolationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwisePolynomialFESpaceInternal

/-! The spatial Scott–Zhang estimate and joint reproduction needed at the
interior and outgoing Radau stages of the Radau companion paper, Lemma 3.1. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "V" => SpatialH10 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω

/-- A single spatial operator serves the whole marking. The estimate holds
for arbitrary Dirichlet data. Simultaneous local polynomiality on the marked
cells gives simultaneous reproduction. -/
def PlaneNVBMeshV2.HasMarkedSpatialInterpolation
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {d : ℕ // 1≤d}) (C : ℝ) : Prop :=
  ∀ S : Finset (Fin M.val.leafNodes.length),
    ∃ L : V →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
      (∀ u, M.fullInvDiameterMassNormInternal (u.value.val-(L u).val.value.val)+‖L u‖≤C*‖u‖) ∧
      ∀ u, (∀ n ∈ S,heatCellwiseDegreeLE ⟨2,Nat.zero_lt_succ 1⟩ Ω p
        (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior u) →
        ∀ n ∈ S,M.cellL2RestrictionInternal _ (List.get_mem _ n) (L u).val.value.val =
          M.cellL2RestrictionInternal _ (List.get_mem _ n) u.value.val

/-- The unmarked bound used by the planar inf-sup proof follows by choosing
the empty spatial marking. -/
theorem planeNVB_localScottZhang_of_markedSpatialInterpolation
    (p : {d : ℕ // 1≤d}) {C : ℝ} (positive : 0<C)
    (marked : ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a, M.HasMarkedSpatialInterpolation p C) :
    PlaneNVBLocalScottZhangFamilyInternal a p := by
  refine ⟨C,positive,?_⟩
  intro M
  obtain ⟨L,estimate,_⟩ := marked M ∅
  refine ⟨L,fun u => ?_⟩
  have equal (v : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
      Real.sqrt (M.localInvDiameterMassSqInternal v) = M.fullInvDiameterMassNormInternal v := by
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro l _
    dsimp only
    rw [div_eq_mul_inv,mul_pow,mul_comm]
  exact (congrArg (·+‖L u‖) (equal _)).le.trans (estimate u)

end SpaceTimeOptimality.Optimality
