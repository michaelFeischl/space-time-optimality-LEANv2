module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingFunctionalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatProjectedLoadShiftCancellationInternal

/-! The common initial-data lifting cancels from projected dual load
increments on every pair of nested physical slabs in reachable meshes. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- One actual initial ramp and its dual functional work on every reachable
mesh. For every nested slab pair and every dual load, subtracting that same
functional leaves the projected-load increment unchanged. -/
theorem PlaneNVBSpaceTimeMeshV2.firstSlabRamp_projected_increment_internal
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {m : ℕ // 2 ≤ m}) (p : {d : ℕ // 1 ≤ d})
    (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩)) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
    let b := P.time.cut (⟨0, P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ
    let A := heatVariationalLaplacianInternal n₂ Ω
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,
      ((show Lp V₂ 2 μT from X.val.1) =ᵐ[μT] fun t => max (1 - t / b) 0 • x) ∧
      heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
        (heatAmbientAsWeakGraphInternal n₂ Ω T X) = x.value.val ∧
      let G := (show Lp (SpatialH10Dual n₂ Ω) 2 μT from X.val.2.val.2) + A.compLp X.val.1
      ∀ (Q U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
        Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q →
        Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P U →
        ∀ (j : Fin Q.time.slabCount) (l : Fin U.time.slabCount)
          (hs : U.time.slab l ⊆ Q.time.slab j),
          let ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono l.castSucc_lt_succ)).mp hs
          let hlo : 0 ≤ Q.time.cut j.castSucc := by
            rw [← Q.time.cut_zero]
            exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
          let hhi : Q.time.cut j.succ ≤ T.val := by
            rw [← Q.time.cut_last]
            exact Q.time.cut_strictMono.monotone (Fin.le_last _)
          let R := heatSubintervalL2RestrictInternal (E := SpatialH10Dual n₂ Ω) ends.2 ends.1
          let Pc := heatHilbertSlabPolynomialProjection_internal
            (E := SpatialH10Dual n₂ Ω) k.val _ _ (Q.time.cut_strictMono j.castSucc_lt_succ)
          let Pf := heatHilbertSlabPolynomialProjection_internal
            (E := SpatialH10Dual n₂ Ω) k.val _ _ (U.time.cut_strictMono l.castSucc_lt_succ)
          let Wc := heatSubintervalL2RestrictInternal hlo hhi G
          let Wf := heatSubintervalL2RestrictInternal (hlo.trans ends.2) (ends.1.trans hhi) G
          ∀ g, Pf (R g - Wf) - R (Pc (g - Wc)) = Pf (R g) - R (Pc g) := by
  classical
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro b A
  have lift := P.firstSlabRamp_functional_internal k p x hx
  let X := lift.choose
  have hX := lift.choose_spec
  refine ⟨X, hX.1, hX.2.1, ?_⟩
  intro G Q U hQ hU j l hs ends hlo hhi R Pc Pf Wc Wf g
  have hc := (hX.2.2 Q hQ).choose_spec.2.2 j
  have hf := (hX.2.2 U hU).choose_spec.2.2 l
  exact heatProjectedLoad_shift_cancel_internal k.val hlo hhi ends.2 ends.1
    (U.time.cut_strictMono l.castSucc_lt_succ) G hc hf g

end SpaceTimeOptimality.Optimality
