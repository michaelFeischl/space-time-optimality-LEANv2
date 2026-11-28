module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialEligibleInternal

/-! Conservative cited-provider interfaces at one fixed spatial forest
family and one common stability constant. Each analytic constant is chosen
before the estimates are applied to data, levels or runs in that family. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- One fixed family of physical spatial meshes carries a single
constant for both original projector estimates. -/
def OneDimFixedFamilyProjectorsInternal (p : {q : ℕ // 1≤q})
    (family : Set (OneDimForestMesh domain roots)) (Cstb : {c : ℝ // 0<c}) : Prop :=
  ∀ M∈family, OneDimUniformCitedProjectorsAtInternal p Cstb M

/-- All spatial projection sites of one space–time mesh belong to the
fixed family, including the outgoing reduced endpoint mesh on every slab. -/
def OneDimSpaceTimeMesh.UsesSpatialFamilyInternal (Q : OneDimSpaceTimeMesh domain roots T)
    (family : Set (OneDimForestMesh domain roots)) : Prop :=
  ∀ i, Q.spatial i∈family ∧ Q.reducedSpatial i∈family

/-- A single family projector estimate gives the actual bounds at the
projection sites of each covered space–time mesh. -/
theorem oneDimFixedFamily_usedProjectors_internal {p : {q : ℕ // 1≤q}}
    {family : Set (OneDimForestMesh domain roots)} {Cstb : {c : ℝ // 0<c}}
    (hfamily : OneDimFixedFamilyProjectorsInternal p family Cstb) (Q : OneDimSpaceTimeMesh domain roots T)
    (hQ : Q.UsesSpatialFamilyInternal family) : OneDimUniformCitedUsedProjectorsInternal p Cstb Q :=
  fun i => ⟨hfamily _ (hQ i).1,hfamily _ (hQ i).2⟩

variable (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
  (family : Set (OneDimForestMesh domain roots)) (Cstb : {c : ℝ // 0<c})
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- Augmented ordinary-test inf–sup on the covered members of a fixed
projector-stable family, with its constant fixed before any mesh or trial. -/
def OneDimFixedFamilyCitedAugmentedInternal : Prop :=
  OneDimFixedFamilyProjectorsInternal p family Cstb →
    ∃ γ : {a : ℝ // 0<a}, ∀ M : Mesh, M.val.UsesSpatialFamilyInternal family →
      OneDimAugmentedRadauInfSupInternal M.val p k γ.val

/-- Reliability on the covered members of this one projector-stable
family. One R works before the choice of data, continuous solution or mesh. -/
def OneDimFixedFamilyCitedReliabilityInternal : Prop :=
  OneDimFixedFamilyProjectorsInternal p family Cstb →
    ∃ R : {a : ℝ // 0<a}, ∀ M : Mesh, M.val.UsesSpatialFamilyInternal family →
      ∀ (u₀ : SpatialH10 n₁ Ω) (f : Lp (SpatialL2 n₁ Ω) 2 μT)
        (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
        OneDimCitedReliabilityAtInternal P p k Cg Cr hP R.val M u₀ f hf

/-- The two cited one-sided spatial estimates at actual covered nested
pairs in a single fixed projector-stable family. Both constants are fixed
in advance of the choice of pair, patches, data, or difference trial. -/
def OneDimFixedFamilyCitedSpatialInternal : Prop :=
  OneDimFixedFamilyProjectorsInternal p family Cstb →
    ∃ Λ1 Λ2 : {a : ℝ // 0<a}, ∀ Q U : Mesh, Q.val.Reachable k U.val →
      Q.val.UsesSpatialFamilyInternal family → U.val.UsesSpatialFamilyInternal family →
      ∀ (u₀ : SpatialH10 n₁ Ω),
        u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩) →
        ∀ (f : Lp (SpatialL2 n₁ Ω) 2 μT), OneDimModelLoadHasInitialH1Internal domain roots T P f →
        ∀ e : OneDimRadauTrialGlobalLpIntersection domain roots T U.val p k,
          e.val.val=(oneDimRadauSolution domain roots T p k Cg Cr P hP U f u₀.value.val).val.val-
            (oneDimRadauSolution domain roots T p k Cg Cr P hP Q f u₀.value.val).val.val →
          OneDimCitedSpatialAtInternal p k Λ1.val Λ2.val domain roots T Cg Cr P hP Q U f u₀.value.val e

/-- Backward application of the stronger all-site estimates. Fixed-family
root consumers can take the three weaker input types independently. -/
theorem oneDimFixedFamilyCited_of_uniform_internal
    (ha : OneDimUniformCitedAugmentedInternal p k Cstb Cg Cr)
    (hr : OneDimUniformCitedReliabilityInternal p k)
    (Λ1 Λ2 : ℝ) (hs : OneDimCitedSpatialEligibleEstimatesInternal p k Cr Λ1 Λ2) :
    OneDimFixedFamilyCitedAugmentedInternal P p k Cg Cr family Cstb ∧
    OneDimFixedFamilyCitedReliabilityInternal P p k Cg Cr hP family Cstb ∧
    OneDimFixedFamilyCitedSpatialInternal P p k Cg Cr hP family Cstb := by
  constructor
  · intro hfamily
    obtain ⟨γ,hγ⟩ := ha
    exact ⟨γ,fun M hM => hγ P hP M (oneDimFixedFamily_usedProjectors_internal hfamily M.val hM)⟩
  constructor
  · intro hfamily
    obtain ⟨R,hR⟩ := hr
    exact ⟨R,fun M hM => hR Cg Cr Cstb P hP M (oneDimFixedFamily_usedProjectors_internal hfamily M.val hM)⟩
  · intro hfamily
    exact ⟨⟨Λ1,hs.1⟩,⟨Λ2,hs.2.1⟩,fun Q U href hQ hU =>
      hs.2.2 Cstb domain roots T Cg P hP Q U href (oneDimFixedFamily_usedProjectors_internal hfamily Q.val hQ)
        (oneDimFixedFamily_usedProjectors_internal hfamily U.val hU)⟩

end SpaceTimeOptimality.Optimality
