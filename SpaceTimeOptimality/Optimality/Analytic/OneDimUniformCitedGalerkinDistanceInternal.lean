module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimUniformCitedEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimResolvedWeakHeatSolutionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointQuasiBestInternal

/-! Physical graph distances used in the interval price comparison and
Galerkin transfer. The fine mesh and the comparison or output mesh need
not be nested. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- The pooled estimator costs exactly a factor √2 in the graph norm
when reliability is given by the sum of the two collective indicators. -/
theorem oneDimCitedReliability_pooled_internal (R : ℝ) (hR : 0≤R) (M : Mesh)
    (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
    (h : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R M u₀ f hf)
    (u : HeatAmbientXFTCIntersection n₁ Ω T) (hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u) :
    ‖heatAmbientGraphPointInternal n₁ Ω T u-oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val‖ ≤
      Real.sqrt 2*R*oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf := by
  have hη : 0≤oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR) hη)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  exact oneDimCitedReliability_pooled_sq_internal P p k Cg Cr hP R hR M u₀ f hf h₀ h u hu

/-- Reliability on the two actual comparison sites bounds their full
physical distance through the same resolved continuous heat solution. -/
theorem oneDimSelectedGalerkin_distance_of_reliability_internal (R : ℝ) (hR : 0≤R) (F Q : Mesh)
    (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
    (hF : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R F u₀ f hf)
    (hQ : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R Q u₀ f hf) :
    let z (M : Mesh) := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val
    let η (M : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
    ‖z F-z Q‖≤Real.sqrt 2*R*(η F+η Q) := by
  intro z η
  obtain ⟨u,hu,_⟩ := oneDimResolvedWeakHeatSolution_existsUnique_internal P p u₀ h₀ f
  let x := heatAmbientGraphPointInternal n₁ Ω T u
  have h1 : ‖x-z F‖≤Real.sqrt 2*R*η F := oneDimCitedReliability_pooled_internal P p k Cg Cr hP R hR F u₀ h₀ f hf hF u hu
  have h2 : ‖x-z Q‖≤Real.sqrt 2*R*η Q := oneDimCitedReliability_pooled_internal P p k Cg Cr hP R hR Q u₀ h₀ f hf hQ u hu
  calc
    _ ≤ ‖z F-x‖+‖x-z Q‖ := by simpa only [dist_eq_norm] using dist_triangle (z F) x (z Q)
    _ = ‖x-z F‖+‖x-z Q‖ := by rw [norm_sub_rev (z F) x]
    _ ≤ Real.sqrt 2*R*η F+Real.sqrt 2*R*η Q := add_le_add h1 h2
    _ = _ := (mul_add ..).symm

/-- The spatial term in the price-comparison lemma is the actual
L²(0,T;H₀¹) distance of the two selected trial functions. The common
constant precedes the choice of both eligible meshes and all data. -/
theorem oneDimUniformCited_spatialGalerkinDistance_internal
    (hr : OneDimUniformCitedReliabilityInternal p k) :
    ∃ R : {a : ℝ // 0<a}, ∀ (Cstb : {c : ℝ // 0<c}) (F Q : Mesh),
      OneDimUniformCitedUsedProjectorsInternal p Cstb F.val →
      OneDimUniformCitedUsedProjectorsInternal p Cstb Q.val →
      ∀ (u₀ : SpatialH10 n₁ Ω) (_h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
        let s (M : Mesh) := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
        let η (M : Mesh) := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
        ‖(s F).val.val-(s Q).val.val‖ ≤ R.val*(η F+η Q) := by
  obtain ⟨R,hR⟩ := hr
  refine ⟨⟨Real.sqrt 2*R.val,mul_pos (by norm_num) R.property⟩,?_⟩
  intro Cstb F Q hPF hPQ u₀ h₀ f hf s η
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
  exact low.trans (oneDimSelectedGalerkin_distance_of_reliability_internal P p k Cg Cr hP R.val R.property.le F Q
    u₀ h₀ f hf (hR Cg Cr Cstb P hP F hPF u₀ f hf) (hR Cg Cr Cstb P hP Q hPQ u₀ f hf))

/-- Graph part of the manuscript's Galerkin transfer estimate. On any
admissible output mesh and any same-initial-trace trial, the output
solution's distance to that trial is controlled by the fine solution's
distance to it and the fine estimator. Only the output stability and
the fine reliability estimate are consumed. -/
theorem oneDimUniformCited_galerkinTransferDistance_internal
    (Cstb : {c : ℝ // 0<c}) (ha : OneDimUniformCitedAugmentedInternal p k Cstb Cg Cr)
    (hr : OneDimUniformCitedReliabilityInternal p k) :
    ∃ K R : {a : ℝ // 0<a}, ∀ (F Q : Mesh),
      OneDimUniformCitedUsedProjectorsInternal p Cstb F.val →
      OneDimUniformCitedUsedProjectorsInternal p Cstb Q.val →
      ∀ (u₀ : SpatialH10 n₁ Ω) (_h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
        (v : OneDimRadauTrialGlobalLpIntersection domain roots T Q.val p k),
        oneDimRadauTrialInitialHTrace domain roots T Q.val p k v=u₀.value.val →
        let z (M : Mesh) := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val
        let w := heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q.val p k v)
        let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP F f u₀.value.val hf
        ‖z Q-w‖ ≤ K.val*(‖z F-w‖+R.val*η) := by
  obtain ⟨γ,hγ⟩ := ha
  obtain ⟨R,hR⟩ := hr
  let C := heatRadauAdjointOperatorBoundInternal (k.val-2)
  have hC : 0<C := heatRadauAdjointOperatorBoundInternal_pos _
  let K := 1+2*C/γ.val
  have hK : 0<K := add_pos zero_lt_one (div_pos (mul_pos zero_lt_two hC) γ.property)
  refine ⟨⟨1+K,by positivity⟩,⟨Real.sqrt 2*R.val,mul_pos (by norm_num) R.property⟩,?_⟩
  intro F Q hPF hPQ u₀ h₀ f hf v hv z w η
  obtain ⟨u,hu,_⟩ := oneDimResolvedWeakHeatSolution_existsUnique_internal P p u₀ h₀ f
  let x := heatAmbientGraphPointInternal n₁ Ω T u
  have hbest : ‖x-z Q‖≤K*‖x-w‖ :=
    oneDimRadauPolynomialAdjoint_quasiBest_internal (p:=p) (k:=k) P Cg Cr hP Q γ.val γ.property (hγ P hP Q hPQ) u₀ f h₀ u hu v hv
  have hrel : ‖x-z F‖≤Real.sqrt 2*R.val*η := oneDimCitedReliability_pooled_internal P p k Cg Cr hP R.val R.property.le F u₀ h₀ f hf
    (hR Cg Cr Cstb P hP F hPF u₀ f hf) u hu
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
