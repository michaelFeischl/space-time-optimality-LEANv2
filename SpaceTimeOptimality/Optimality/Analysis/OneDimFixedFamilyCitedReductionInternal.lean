module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCitedSpatialPointwiseWindowInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimResolvedReliableReductionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFixedFamilyCitedEstimatesInternal

/-! Physical A3 and the positive nested reduction window for one fixed
projector-stable spatial family. Only that family's source estimates are
used, at the actual sites of the finite run. -/

public section

open MeasureTheory Set Filter Topology

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : Subtype (fun m : ℕ => 0 < m)} {T : Subtype (fun t : ℝ => 0 < t)}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) (hP : P.IsAdmissible Cg Cr)
  (family : Set (OneDimForestMesh domain roots)) (Cstb : {c : ℝ // 0 < c})

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0 < d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- A single sublinear coefficient controls every nested block using
the fixed family's Radau stability and reliability estimates. -/
theorem oneDimFixedFamilyCited_quasiOrthogonality_internal
    (hfamily : OneDimFixedFamilyProjectorsInternal p family Cstb)
    (ha : OneDimFixedFamilyCitedAugmentedInternal P p k Cg Cr family Cstb)
    (hr : OneDimFixedFamilyCitedReliabilityInternal P p k Cg Cr hP family Cstb) :
    ∃ c : ℕ → ℝ, (∀ N,0 < c N) ∧ Tendsto (fun N : ℕ => c N/(N:ℝ)) atTop (𝓝 0) ∧
    ∀ (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (M : ℕ → Mesh) (ℓ N : ℕ),
      let I := Finset.Icc ℓ (ℓ+N+1)
      (∀ i∈I, ∀ j∈I, i ≤ j → (M i).val.Reachable k (M j).val) →
      (∀ i∈I, (M i).val.UsesSpatialFamilyInternal family) →
      let z i := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP (M i) f u₀.value.val
      let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP (M ℓ) f u₀.value.val hf
      (∑ i ∈ Finset.Ico ℓ (ℓ+N+1), ‖z (i+1)-z i‖^2) ≤ c N*η^2 := by
  obtain ⟨γ,hγ⟩ := ha hfamily
  obtain ⟨R,hR⟩ := hr hfamily
  obtain ⟨c,hc,hlim,h⟩ := oneDimResolvedQuasiOrthogonality_of_augmented_reliability_internal P p k Cg Cr hP γ.val R.val γ.property R.property.le
  refine ⟨c,hc,hlim,?_⟩
  intro u₀ h₀ f hf M ℓ N I hnest hsites
  apply h u₀ h₀ f hf M ℓ N hnest (fun i hi => hγ (M i) (hsites i hi))
  exact hR (M ℓ) (hsites ℓ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)) u₀ f hf

/-- Every positive prefix using the chosen marked refinement operation
and covered spatial sites attains the requested estimator reduction.
The three fixed-family inputs concern only the cited analytic estimates.
The horizon is fixed before the data, starting mesh, marks and ties. -/
theorem oneDimFixedFamilyCited_nestedReduction_internal
    (hfamily : OneDimFixedFamilyProjectorsInternal p family Cstb)
    (ha : OneDimFixedFamilyCitedAugmentedInternal P p k Cg Cr family Cstb)
    (hr : OneDimFixedFamilyCitedReliabilityInternal P p k Cg Cr hP family Cstb)
    (hs : OneDimFixedFamilyCitedSpatialInternal P p k Cg Cr hP family Cstb)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (rate : {r : ℝ // 0 < r ∧ r < 1}) :
    ∃ L : ℕ, 0 < L ∧ ∀ (u₀ : SpatialH10 n₁ Ω)
      (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f) (M : ℕ→Mesh),
      let η i := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP (M i) f u₀.value.val hf
      let ηloc i := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP (M i) f u₀.value.val hf
      (∀ i < L, 0 < η i ∧ ∃ S : Finset (M i).val.BulkTag,
        (M i).val.IsBulkMarking (fun j => (ηloc i (.inl j)).val) (fun q => (ηloc i (.inr q)).val) θ.val S ∧
        (M i).val.IsNestedMarkedOutputInternal k Cg Cr S.toLeft S.toRight (M (i+1)).val) →
      (∀ i ≤ L, (M i).val.UsesSpatialFamilyInternal family) →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ η i ≤ rate.val*η 0 := by
  obtain ⟨γ,hγ⟩ := ha hfamily
  obtain ⟨R,hR⟩ := hr hfamily
  obtain ⟨Λ1,Λ2,hsp⟩ := hs hfamily
  let K := 1+2*heatRadauAdjointOperatorBoundInternal (k.val-2)/γ.val
  have hK : 0 ≤ K := add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two (heatRadauAdjointOperatorBoundInternal_pos _).le) γ.property.le)
  obtain ⟨L,hL,h⟩ := oneDimCitedSpatialPointwise_window_internal P p k Cg Cr hP Λ1.val Λ2.val Λ1.property Λ2.property γ.val R.val K γ.property R.property.le hK θ rate
  refine ⟨L,hL,?_⟩
  intro u₀ h₀ f hf M η ηloc hstep hsites
  obtain ⟨u,hu,_⟩ := oneDimResolvedWeakHeatSolution_existsUnique_internal P p u₀ h₀ f
  apply h u₀ h₀ f hf u hu M
  · intro i hi
    obtain ⟨hpos,S,hm,hout⟩ := hstep i hi
    obtain ⟨W,hW,href,_⟩ := (M i).val.exists_nestedMarkedRefinement_internal k Cg Cr (M i).property.2 S.toLeft S.toRight
    have he := ((M i).val.existsUnique_nestedMarkedOutput_internal k Cg Cr S.toLeft S.toRight).unique hW hout
    rw [he] at href
    exact ⟨hpos,S,hm,hout,hsp (M i) (M (i+1)) href (hsites i hi.le) (hsites (i+1) hi) u₀ h₀ f hf⟩
  · exact fun i hi => hγ (M i) (hsites i hi)
  · exact hR (M 0) (hsites 0 (Nat.zero_le L)) u₀ f hf
  · exact oneDimRadauPolynomialAdjoint_quasiBest_internal (p:=p) (k:=k) P Cg Cr hP (M L) γ.val γ.property
      (hγ (M L) (hsites L le_rfl)) u₀ f

end SpaceTimeOptimality.Optimality
