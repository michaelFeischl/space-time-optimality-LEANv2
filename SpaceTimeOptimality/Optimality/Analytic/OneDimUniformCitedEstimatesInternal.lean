module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimHeatErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousRadauInfSupTransferInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimMeshSizeWeightedL2
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialH10ProjectionCharacterization

/-! Source interfaces for the cited interval Radau stability and reliability
theorems. Each records the physical estimates and their constant order.
The projection premises concern only the slab and reduced meshes actually
used by the estimate. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})

/-- Both manuscript projector estimates on one actual spatial partition,
with one common positive constant. -/
def OneDimUniformCitedProjectorsAtInternal {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
    (p : {q : ℕ // 1≤q}) (Cstb : {c : ℝ // 0<c}) (M : OneDimForestMesh domain roots) : Prop :=
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  (∀ v : SpatialL2 n₁ domain.openDomain, M.inverseWeightedL2Norm (oneDimSpatialL2Projection domain roots p M v)
    ≤ Cstb.val*M.inverseWeightedL2Norm v) ∧
  (∀ v : SpatialH10 n₁ domain.openDomain, ‖oneDimSpatialH10Projection domain roots p M v‖ ≤ Cstb.val*‖v‖)

/-- Spatial projection sites of the ordinary Radau test projection on Q:
the actual slab meshes and the outgoing reduced spatial meshes. -/
def OneDimUniformCitedUsedProjectorsInternal {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
    {T : {t : ℝ // 0<t}} (p : {q : ℕ // 1≤q}) (Cstb : {c : ℝ // 0<c})
    (Q : OneDimSpaceTimeMesh domain roots T) : Prop :=
  ∀ i, OneDimUniformCitedProjectorsAtInternal p Cstb (Q.spatial i) ∧
       OneDimUniformCitedProjectorsAtInternal p Cstb (Q.reducedSpatial i)

/-- The positive augmented inf-sup constant in the cited manuscript is
chosen from p, k, the two fixed admissibility constants and Cstb. Every
interval simplex has the same shape regularity. -/
def OneDimUniformCitedAugmentedInternal (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cstb : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) : Prop :=
  ∃ γ : {a : ℝ // 0<a}, ∀ {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (_hP : P.IsAdmissible Cg Cr)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P),
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    OneDimUniformCitedUsedProjectorsInternal p Cstb M.val → OneDimAugmentedRadauInfSupInternal M.val p k γ.val

/-- The reliability half of the cited theorem on admissible interval
meshes. Its positive constant precedes even the admissibility parameters
and projector constant. Data and numerical levels follow it. -/
def OneDimUniformCitedReliabilityInternal (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) : Prop :=
  ∃ R : {a : ℝ // 0<a}, ∀ {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (Cg : {c : ℝ // 1≤c}) (Cr Cstb : {c : ℝ // 0<c})
    (P : OneDimSpaceTimeMesh domain roots T) (hP : P.IsAdmissible Cg Cr)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P),
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    OneDimUniformCitedUsedProjectorsInternal p Cstb M.val →
    ∀ (u₀ : SpatialH10 n₁ domain.openDomain)
      (f : Lp (SpatialL2 n₁ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R.val M u₀ f hf

/-- Apply the two cited inputs with the same fixed physical projector
constant on precisely those comparison meshes where they are consumed. -/
theorem oneDimUniformCited_estimates_internal
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (Cstb : {c : ℝ // 0<c})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (ha : OneDimUniformCitedAugmentedInternal p k Cstb Cg Cr) (hr : OneDimUniformCitedReliabilityInternal p k) :
    ∃ γ R : {a : ℝ // 0<a}, ∀ {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
      (P : OneDimSpaceTimeMesh domain roots T) (hP : P.IsAdmissible Cg Cr)
      (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P),
      letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      OneDimUniformCitedUsedProjectorsInternal p Cstb M.val →
      OneDimAugmentedRadauInfSupInternal M.val p k γ.val ∧
        ∀ (u₀ : SpatialH10 n₁ domain.openDomain)
          (f : Lp (SpatialL2 n₁ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
          (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
          OneDimCitedReliabilityAtInternal P p k Cg Cr hP R.val M u₀ f hf := by
  obtain ⟨γ,hγ⟩ := ha
  obtain ⟨R,hR⟩ := hr
  exact ⟨γ,R,fun P hP M hp => ⟨hγ P hP M hp,hR Cg Cr Cstb P hP M hp⟩⟩

end SpaceTimeOptimality.Optimality
