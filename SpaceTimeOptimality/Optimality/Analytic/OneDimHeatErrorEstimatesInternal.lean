module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauModelEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousGraphTrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphBilinearInternal

/-! Source use sites of the continuous heat equation, reliability and
quasi-best approximation. The predicates specify the cited bounds and are
not assertions that either estimate holds for an arbitrary spatial family. -/

@[expose] public section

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

/-- The true continuous source problem: the original initial H trace and the
global physical heat equation for every L²(0,T;H₀¹) test. -/
def OneDimExactWeakHeatSolutionInternal (f : Lp (SpatialL2 n₁ Ω) 2 μT)
    (u₀ : SpatialL2 n₁ Ω) (u : HeatAmbientXFTCIntersection n₁ Ω T) : Prop :=
  let z := heatAmbientGraphPointInternal n₁ Ω T u
  z.snd=u₀ ∧ ∀ v : Lp (SpatialH10 n₁ Ω) 2 μT,
    heatAmbientGraphBilinearInternal n₁ Ω T z v =
      heatTimeDualPairingInternal n₁ Ω T ((spatialGelfandPivotCLMInternal n₁ Ω).compLp f) v

/-- Genuine source energy coordinates of the original selected heat solver. -/
noncomputable def oneDimOriginalSolutionGraphPointInternal (M : Mesh)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (u₀ : SpatialL2 n₁ Ω) : HeatAmbientGraphCoordinatesInternal n₁ Ω T :=
  heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T M.val p k
    (oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀))

/-- Reliability use site of the Radau companion paper. The manuscript uses the
sum of the temporal and spatial collective estimators on its right side. -/
def OneDimCitedReliabilityAtInternal (Crel : ℝ) (M : Mesh) (u₀ : SpatialH10 n₁ Ω)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f) : Prop :=
  let η := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
  let t := ∑ i : Fin M.val.time.slabCount, (η (.inl i)).val
  let s := ∑ i : Fin M.val.time.slabCount, ∑ j : Fin (M.val.spatial i).cells.length, (η (.inr ⟨i,j⟩)).val
  u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩) →
  ∀ u : HeatAmbientXFTCIntersection n₁ Ω T, OneDimExactWeakHeatSolutionInternal f u₀.value.val u →
    ‖heatAmbientGraphPointInternal n₁ Ω T u - oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val‖ ≤ Crel*(Real.sqrt t+Real.sqrt s)

/-- Quasi-best use site of the Radau companion paper, in its equivalent
all-competitor form at the same resolved initial trace. -/
def OneDimCitedQuasiBestAtInternal (Cbest : ℝ) (M : Mesh) (u₀ : SpatialH10 n₁ Ω)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) : Prop :=
  u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩) →
  ∀ u : HeatAmbientXFTCIntersection n₁ Ω T, OneDimExactWeakHeatSolutionInternal f u₀.value.val u →
    ∀ v : OneDimRadauTrialGlobalLpIntersection domain roots T M.val p k,
    oneDimRadauTrialInitialHTrace domain roots T M.val p k v=u₀.value.val →
      let z := heatAmbientGraphPointInternal n₁ Ω T u
      ‖z-oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val‖ ≤
        Cbest*‖z-heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T M.val p k v)‖

/-- Pass from the reliability source's sum of two collective indicators to the
algorithm's actual pooled estimator, with squared constant exactly 2 Crel². -/
theorem oneDimCitedReliability_pooled_sq_internal (Crel : ℝ) (hrel : 0≤Crel) (M : Mesh) (u₀ : SpatialH10 n₁ Ω)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
    (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (h : OneDimCitedReliabilityAtInternal P p k Cg Cr hP Crel M u₀ f hf)
    (u : HeatAmbientXFTCIntersection n₁ Ω T) (hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u) :
    ‖heatAmbientGraphPointInternal n₁ Ω T u-oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val‖^2 ≤
      2*Crel^2*(oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf)^2 := by
  let η := oneDimRadauModelLocalIndicatorSqInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
  let t := ∑ i : Fin M.val.time.slabCount, (η (.inl i)).val
  let s := ∑ i : Fin M.val.time.slabCount, ∑ j : Fin (M.val.spatial i).cells.length, (η (.inr ⟨i,j⟩)).val
  have ht : 0≤t := Finset.sum_nonneg (fun i _ => (η (.inl i)).property)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (η (.inr ⟨i,j⟩)).property))
  have ha : (Real.sqrt t+Real.sqrt s)^2≤2*(t+s) := by
    nlinarith only [sq_nonneg (Real.sqrt t-Real.sqrt s),Real.sq_sqrt ht,Real.sq_sqrt hs]
  have he := oneDimRadauModelEstimatorInternal_sq domain roots T p k Cg Cr P hP M f u₀.value.val hf
  rw [he]
  calc
    _ ≤ (Crel*(Real.sqrt t+Real.sqrt s))^2 := pow_le_pow_left₀ (norm_nonneg _) (h h₀ u hu) _
    _ = Crel^2*(Real.sqrt t+Real.sqrt s)^2 := mul_pow .. 
    _ ≤ Crel^2*(2*(t+s)) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = _ := by change Crel^2*(2*(t+s))=2*Crel^2*(t+s); ring

end SpaceTimeOptimality.Optimality
