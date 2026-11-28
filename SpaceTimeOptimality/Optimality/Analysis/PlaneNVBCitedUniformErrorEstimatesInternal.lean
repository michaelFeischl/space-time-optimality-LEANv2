module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedRadauInfSupInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal

/-! Uniform hypotheses for reliability and quasi-best approximation on the actual projector meshes. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- The augmented bound chooses γ before the horizon and mesh, with exactly
its cited dependence on degrees, grading, reverse CFL and projector bound. -/
def PlaneNVBCitedUniformAugmentedInternal
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cstb : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) : Prop :=
  ∃ γ : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
    Q.IsAdmissibleInternal Cg Cr → Q.UsesMassProjectorStabilityInternal p Cstb →
    PlaneNVBAugmentedRadauInfSupInternal Q p k γ.val

/-- The quasi-best constant is uniform before every horizon, comparison,
initial value and forcing, on meshes with the stated actual projector bounds. -/
def PlaneNVBCitedUniformQuasiBestInternal
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cstb : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) : Prop :=
  ∃ K : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (Q : P.ComparisonMeshInternal k Cg Cr),
    Q.val.UsesMassProjectorStabilityInternal p Cstb →
    ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (hx : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      PlaneNVBCitedQuasiBestAtInternal P p k Cg Cr K Q x hx f

/-- Reliability's constant precedes even the projector, grading and CFL
bounds: the source states dependence only on k, p and fixed shape regularity.
The original-slab load derivative is transported to Q by actual refinement. -/
def PlaneNVBCitedUniformReliabilityInternal
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) : Prop :=
  ∃ R : {c : ℝ // 0<c}, ∀ (Cstb : {c : ℝ // 0<c})
    {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Q : P.ComparisonMeshInternal k Cg Cr),
    Q.val.UsesMassProjectorStabilityInternal p Cstb →
    ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (hx : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f),
      PlaneNVBCitedReliabilityAtInternal P p k Cg Cr R Q x hx f hf

end SpaceTimeOptimality.Optimality
