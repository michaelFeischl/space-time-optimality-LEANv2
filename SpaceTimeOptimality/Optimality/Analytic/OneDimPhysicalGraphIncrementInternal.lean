module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalQuasiOrthogonalityWindowInternal

/-! The common first-slab lift cancels as a full Hilbert graph point,
including its global weak derivative and initial pivot trace. -/

public section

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

/-- Exact identity of the selected homogeneous graph point with the original
selected solver graph minus the same initial-mesh lift. -/
theorem oneDimShiftedGraphPoint_sub_lift_internal
    (M : Mesh) (u₀ : SpatialH10 n₁ Ω)
    (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    let pt := heatAmbientGraphPointInternal n₁ Ω T
    let u := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
    let w := oneDimFirstSlabLiftingInternal P p k u₀ h₀
    oneDimSelectedShiftedGraphPointInternal P p k Cg Cr hP M u₀ h₀ f =
      pt (oneDimRadauTrialAmbientX_internal domain roots T M.val p k u) - pt (oneDimRadauTrialAmbientX_internal domain roots T P p k w) := by
  intro pt u w
  let H := oneDimShiftedAlternateGalerkin_selected_internal P p k u₀ h₀ Cg Cr hP M f
  obtain ⟨e,_,he⟩ := (oneDimHomogeneousGraphTrial_mem_iff_internal M.val p k H.choose.val).mp H.choose.property
  let A := oneDimRadauTrialAmbientX_internal domain roots T M.val p k
  let Aw := oneDimRadauTrialAmbientX_internal domain roots T P p k w
  have hu : (A u).val.1=u.val.val := oneDimRadauTrialAmbientX_value_internal domain roots T M.val p k u
  have hw : Aw.val.1=w.val.val := oneDimRadauTrialAmbientX_value_internal domain roots T P p k w
  have hwr := (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ M.val M.property.1).choose_spec.1.1
  have hvalue : (A e).val.1=(A u).val.1-Aw.val.1 := by
    calc
      _ = H.choose.val.fst.snd := congrArg (fun z : HeatAmbientGraphCoordinatesInternal n₁ Ω T => z.fst.snd) he
      _ = _ := H.choose_spec.1.trans (congrArg₂ (·-·) hu.symm (hwr.trans hw.symm))
  exact he.symm.trans (heatAmbientGraphPoint_sub_internal n₁ Ω T (A u) Aw (A e) hvalue)

/-- The entire increment, not just the Bochner value, equals the difference
of the two original selected solver graph points. -/
theorem oneDimShiftedGraphPoint_increment_internal
    (M N : Mesh) (u₀ : SpatialH10 n₁ Ω)
    (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    let orig (Q : Mesh) := heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q.val p k
      (oneDimRadauSolution domain roots T p k Cg Cr P hP Q f u₀.value.val))
    oneDimSelectedShiftedGraphPointInternal P p k Cg Cr hP N u₀ h₀ f -
        oneDimSelectedShiftedGraphPointInternal P p k Cg Cr hP M u₀ h₀ f = orig N-orig M := by
  rw [oneDimShiftedGraphPoint_sub_lift_internal P p k Cg Cr hP N u₀ h₀ f,oneDimShiftedGraphPoint_sub_lift_internal P p k Cg Cr hP M u₀ h₀ f]
  abel

end SpaceTimeOptimality.Optimality
