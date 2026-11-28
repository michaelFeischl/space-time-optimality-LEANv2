module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFixedFamilyCitedEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchMeshGalerkinEnergyInternal

/-! The fixed-family reliability input at the two actual price-comparison
sites. No estimate on another spatial family is required. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- Price comparison under reliability at exactly F,Q. This applies as
well when reliability at an ungraded comparison mesh is proved directly. -/
theorem oneDimSearchMesh_comparison_of_reliability_internal (R : ℝ) (hR : 0≤R) (F Q : Mesh)
    (u₀ : SpatialH10 n₁ Ω)
    (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
    (hF : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R F u₀ f hf)
    (hQ : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R Q u₀ f hf) :
    let s (M : Mesh) := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
    let η (M : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
    (∑ q : Q.val.PrismTag, oneDimSearchPrismComparisonEnergyInternal Q.val p (s F).val.val f q) ≤
      (2*R^2+1)*(η F+η Q)^2 := by
  intro s η
  let z (M : Mesh) := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val
  let d := z F-z Q
  let D := Lp (SpatialH10Dual n₁ Ω) 2 μT
  let V := Lp (SpatialH10 n₁ Ω) 2 μT
  have hs (M : Mesh) : (z M).fst.snd=(s M).val.val :=
    oneDimRadauTrialAmbientX_value_internal domain roots T M.val p k (s M)
  have low : ‖d.fst.snd‖≤‖d‖ := (WithLp.norm_snd_le (p:=2) (α:=D) (β:=V) d.fst).trans
    (WithLp.norm_fst_le (p:=2) (α:=WithLp 2 (D × V)) (β:=SpatialL2 n₁ Ω) d)
  change ‖(z F).fst.snd-(z Q).fst.snd‖≤‖z F-z Q‖ at low
  rw [hs F,hs Q] at low
  have hg := low.trans (oneDimSelectedGalerkin_distance_of_reliability_internal P p k Cg Cr hP R hR F Q u₀ h₀ f hf hF hQ)
  change _ ≤ Real.sqrt 2*R*(η F+η Q) at hg
  have hg2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hg2
  have hη (M : Mesh) : 0≤η M := Real.sqrt_nonneg _
  have hrest := (oneDimSelected_weightedResidualSum_le_estimator_internal P p k Cg Cr hP Q f u₀.value.val hf).trans
    (pow_le_pow_left₀ (hη Q) (le_add_of_nonneg_left (hη F)) 2)
  apply (oneDimSearchMesh_galerkinComparisonEnergy_internal Q.val p k (s Q) (s F).val.val f).trans
  exact (add_le_add hg2 hrest).trans_eq (by ring)

/-- Choose one coefficient for the fixed spatial family before any
comparison, initial datum, forcing or measured level is chosen. -/
theorem oneDimFixedFamilyCited_searchMeshComparison_internal
    (family : Set (OneDimForestMesh domain roots)) (Cstb : {c : ℝ // 0<c})
    (hfamily : OneDimFixedFamilyProjectorsInternal p family Cstb)
    (hr : OneDimFixedFamilyCitedReliabilityInternal P p k Cg Cr hP family Cstb) :
    ∃ C : {a : ℝ // 0<a}, ∀ F Q : Mesh, F.val.UsesSpatialFamilyInternal family → Q.val.UsesSpatialFamilyInternal family →
      ∀ (u₀ : SpatialH10 n₁ Ω) (_h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
        let s (M : Mesh) := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
        let η (M : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
        (∑ q : Q.val.PrismTag, oneDimSearchPrismComparisonEnergyInternal Q.val p (s F).val.val f q) ≤
          C.val*(η F+η Q)^2 := by
  obtain ⟨R,hR⟩ := hr hfamily
  exact ⟨⟨2*R.val^2+1,by positivity⟩,fun F Q hF hQ u₀ h₀ f hf =>
    oneDimSearchMesh_comparison_of_reliability_internal P p k Cg Cr hP R.val R.property.le F Q u₀ h₀ f hf
      (hR F hF u₀ f hf) (hR Q hQ u₀ f hf)⟩

/-- Graph transfer to any same-trace trial on another covered output
mesh. Augmented stability is used on the output only, and reliability
is used on the fine source mesh only. -/
theorem oneDimFixedFamilyCited_galerkinTransfer_internal
    (family : Set (OneDimForestMesh domain roots)) (Cstb : {c : ℝ // 0<c})
    (hfamily : OneDimFixedFamilyProjectorsInternal p family Cstb)
    (ha : OneDimFixedFamilyCitedAugmentedInternal P p k Cg Cr family Cstb)
    (hr : OneDimFixedFamilyCitedReliabilityInternal P p k Cg Cr hP family Cstb) :
    ∃ K R : {a : ℝ // 0<a}, ∀ (F Q : Mesh), F.val.UsesSpatialFamilyInternal family → Q.val.UsesSpatialFamilyInternal family →
      ∀ (u₀ : SpatialH10 n₁ Ω) (_h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
        (v : OneDimRadauTrialGlobalLpIntersection domain roots T Q.val p k),
        oneDimRadauTrialInitialHTrace domain roots T Q.val p k v=u₀.value.val →
        let z (M : Mesh) := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val
        let w := heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q.val p k v)
        let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP F f u₀.value.val hf
        ‖z Q-w‖ ≤ K.val*(‖z F-w‖+R.val*η) := by
  obtain ⟨γ,hγ⟩ := ha hfamily
  obtain ⟨R,hR⟩ := hr hfamily
  let C := heatRadauAdjointOperatorBoundInternal (k.val-2)
  have hC : 0<C := heatRadauAdjointOperatorBoundInternal_pos _
  let K := 1+2*C/γ.val
  have hK : 0<K := add_pos zero_lt_one (div_pos (mul_pos zero_lt_two hC) γ.property)
  refine ⟨⟨1+K,by positivity⟩,⟨Real.sqrt 2*R.val,mul_pos (by norm_num) R.property⟩,?_⟩
  intro F Q hF hQ u₀ h₀ f hf v hv z w η
  obtain ⟨u,hu,_⟩ := oneDimResolvedWeakHeatSolution_existsUnique_internal P p u₀ h₀ f
  let x := heatAmbientGraphPointInternal n₁ Ω T u
  have hbest : ‖x-z Q‖≤K*‖x-w‖ :=
    oneDimRadauPolynomialAdjoint_quasiBest_internal (p:=p) (k:=k) P Cg Cr hP Q γ.val γ.property (hγ Q hQ) u₀ f h₀ u hu v hv
  have hrel : ‖x-z F‖≤Real.sqrt 2*R.val*η := oneDimCitedReliability_pooled_internal P p k Cg Cr hP R.val R.property.le F u₀ h₀ f hf
    (hR F hF u₀ f hf) u hu
  have hw : ‖x-w‖≤‖z F-w‖+Real.sqrt 2*R.val*η := calc
    _ ≤ ‖x-z F‖+‖z F-w‖ := by simpa only [dist_eq_norm] using dist_triangle x (z F) w
    _ ≤ Real.sqrt 2*R.val*η+‖z F-w‖ := add_le_add hrel le_rfl
    _ = _ := add_comm _ _
  calc
    _ ≤ ‖z Q-x‖+‖x-w‖ := by simpa only [dist_eq_norm] using dist_triangle (z Q) x w
    _ = ‖x-z Q‖+‖x-w‖ := by rw [norm_sub_rev (z Q) x]
    _ ≤ K*‖x-w‖+‖x-w‖ := add_le_add hbest le_rfl
    _ = (1+K)*‖x-w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity : 0≤1+K)

end SpaceTimeOptimality.Optimality
