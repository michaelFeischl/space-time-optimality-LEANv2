module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimCommonShiftedDualLoadInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOverlayRestrictedShiftedLoadInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAuxiliaryBilinearInfSupInternal

/-! The shifted interval solutions and their auxiliary projected data solve
a single common-load Galerkin equation throughout any nested block. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

/-- Spatial bounded maps commute with the literal Bochner restriction
from the whole time domain to an open physical slab. -/
theorem TimePartition.overlayOpenRestrict_compLp_internal
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : TimePartition T) (i : Fin P.slabCount) (L : E →L[ℝ] H) (g : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    P.overlayOpenRestrictInternal i (L.compLp g)=L.compLp (P.overlayOpenRestrictInternal i g) := by
  let M := ae_mono (heatTimeSlabMeasure_le_global_internal T P i)
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (L.compLp g)).mono_measure (heatTimeSlabMeasure_le_global_internal T P i)),
    M (L.coeFn_compLp g), L.coeFn_compLp (P.overlayOpenRestrictInternal i g),
    MemLp.coeFn_toLp ((Lp.memLp g).mono_measure (heatTimeSlabMeasure_le_global_internal T P i))] with t h1 h2 h3 h4
  exact h1.trans (h2.trans ((congrArg L h4.symm).trans h3.symm))

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
  (P F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "V" => SpatialH10 n₁ Ω
local notation "D" => SpatialH10Dual n₁ Ω
local notation "S" => oneDimConformingFESpaceSubmodule domain roots p F.quasiOrthogonalityOverlayInternal
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))

/-- Projecting the one common shifted load onto each mesh and then applying
the spatial overlay Riesz inverse preserves all auxiliary polynomial moments.
The load on the right does not depend on Q. -/
theorem oneDimOverlayShiftedLoad_common_pairing_internal (f : Lp (SpatialL2 n₁ Ω) 2 μT) (Q : OneDimSpaceTimeMesh domain roots T)
    (hQ : P.Reachable k Q) :
    letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
    let R := heatOverlayLoadRieszInternal S
    let d := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ Q hQ f).choose
    let g := oneDimCommonShiftedLoadInternal P p k u₀ h₀ f
    ∀ z : Q.time.overlayPolynomialLoadSpaceInternal k.val S,
      inner ℝ (R.compLp d) z.val=inner ℝ (R.compLp g) z.val := by
  letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
  letI := spatialH10DualRieszInnerInternal n₁ Ω
  letI : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  intro R d g
  apply Q.time.overlayTemporalProjection_pairing_internal k.val S
  intro i
  rw [Q.time.overlayOpenRestrict_compLp_internal i R d,Q.time.overlayOpenRestrict_compLp_internal i R g]
  have h := oneDimShiftedProjectedDualLoad_eq_projection_internal P p k u₀ h₀ Q hQ f i
  exact (congrArg R.compLp h).trans
    (heatOverlayLoadRiesz_timeProjection_internal S k.val _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (Q.time.overlayOpenRestrictInternal i g)).symm

/-- Every selected physical solution in a fixed terminal overlay has an
auxiliary partner and satisfies the common RHS on the full test product.
Its first coordinate has exactly the original trial minus the fixed lift. -/
theorem oneDimAuxiliaryHeatGalerkin_selected_internal
    (f : Lp (SpatialL2 n₁ Ω) 2 μT)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P) (hF : M.val.Reachable k F) :
    letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
    let W := oneDimHomogeneousGraphTrialInternal M.val p k
    let Y := M.val.radauAdjointTestSpaceInternal p k
    let G := M.val.time.overlayPolynomialLoadSpaceInternal k.val S
    let R := heatOverlayLoadRieszInternal S
    let d := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ M.val M.property.1 f).choose
    let g := R.compLp (oneDimCommonShiftedLoadInternal P p k u₀ h₀ f)
    let u := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
    let w := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ M.val M.property.1
    ∃ x : W, x.val.fst.snd=u.val.val-w.val.val ∧ R.compLp d∈G ∧
      ∀ v : Y, ∀ z : G, heatAuxiliaryBilinearFormInternal (heatAmbientGraphBilinearInternal n₁ Ω T)
        (WithLp.toLp 2 (x.val,R.compLp d)) (v.val,z.val) = inner ℝ g z.val := by
  letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
  intro W Y G R d g u w
  obtain ⟨x,hx,hEq⟩ := oneDimShiftedAlternateGalerkin_selected_internal P p k u₀ h₀ Cg Cr hP M f
  refine ⟨x,hx,oneDimShiftedRestrictedOverlayLoad_mem_internal M.val F p k P u₀ h₀ M.property.1 f,?_⟩
  intro v z
  have h1 := oneDimRestrictedOverlayLoad_pair_internal M.val F p k hF d v
  have h2 := oneDimOverlayShiftedLoad_common_pairing_internal P F p k u₀ h₀ f M.val M.property.1 z
  change heatAmbientGraphBilinearInternal n₁ Ω T x.val v.val + inner ℝ (R.compLp d) (z.val-v.val) = inner ℝ g z.val
  rw [hEq v,inner_sub_right,← h1]
  linarith only [h2]

end SpaceTimeOptimality.Optimality
