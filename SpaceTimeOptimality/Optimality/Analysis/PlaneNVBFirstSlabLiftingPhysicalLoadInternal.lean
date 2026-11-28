module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingCancellationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingProjectedLoadInternal

/-! Cancellation of the common planar lift in the projected loads used by
the actual physical Galerkin solver. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The increment for the shifted dual data equals the pivot image of the
original H-valued solver's projected-load increment. The same lifting is
chosen before every reachable mesh and every physical forcing. -/
theorem PlaneNVBSpaceTimeMeshV2.firstSlabRamp_projectedPhysicalLoad_increment_internal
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
        ∀ (f : Lp (SpatialL2 n₂ Ω) 2 μT)
          (j : Fin Q.time.slabCount) (l : Fin U.time.slabCount)
          (hs : U.time.slab l ⊆ Q.time.slab j),
          let ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono l.castSucc_lt_succ)).mp hs
          let hlo : 0 ≤ Q.time.cut j.castSucc := by
            rw [← Q.time.cut_zero]
            exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
          let hhi : Q.time.cut j.succ ≤ T.val := by
            rw [← Q.time.cut_last]
            exact Q.time.cut_strictMono.monotone (Fin.le_last _)
          let R := heatSubintervalL2RestrictInternal (E := SpatialH10Dual n₂ Ω) ends.2 ends.1
          let J := spatialGelfandPivotCLMInternal n₂ Ω
          let gc := J.compLp (heatRestrictLoadToSlab n₂ Ω T Q.time f j)
          let gf := J.compLp (heatRestrictLoadToSlab n₂ Ω T U.time f l)
          let Hc := (heatTemporalProjectLoadOnSlab n₂ Ω T Q.time k.val f j).evalLp
            (Q.time.cut j.castSucc) (Q.time.cut j.succ)
          let Hf := (heatTemporalProjectLoadOnSlab n₂ Ω T U.time k.val f l).evalLp
            (U.time.cut l.castSucc) (U.time.cut l.succ)
          let Pc := heatHilbertSlabPolynomialProjection_internal
            (E := SpatialH10Dual n₂ Ω) k.val _ _ (Q.time.cut_strictMono j.castSucc_lt_succ)
          let Pf := heatHilbertSlabPolynomialProjection_internal
            (E := SpatialH10Dual n₂ Ω) k.val _ _ (U.time.cut_strictMono l.castSucc_lt_succ)
          let Wc := heatSubintervalL2RestrictInternal hlo hhi G
          let Wf := heatSubintervalL2RestrictInternal (hlo.trans ends.2) (ends.1.trans hhi) G
          Pf (gf - Wf) - R (Pc (gc - Wc)) = J.compLp Hf - R (J.compLp Hc) := by
  classical
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro b A
  have lift := P.firstSlabRamp_projected_increment_internal k p x hx
  let X := lift.choose
  have hX := lift.choose_spec
  refine ⟨X, hX.1, hX.2.1, ?_⟩
  intro G Q U hQ hU f j l hs ends hlo hhi R J gc gf Hc Hf Pc Pf Wc Wf
  let fc := heatRestrictLoadToSlab n₂ Ω T Q.time f j
  let ff := heatRestrictLoadToSlab n₂ Ω T U.time f l
  have hR : R gc = gf := by
    apply Lp.ext
    have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ends.2 ends.1))
    filter_upwards [heatSubintervalL2RestrictInternal_ae ends.2 ends.1 gc,
      (J.coeFn_compLp fc).filter_mono hμ, J.coeFn_compLp ff,
      (heatRestrictLoadToSlab_ae n₂ Ω T Q.time f j).filter_mono hμ,
      heatRestrictLoadToSlab_ae n₂ Ω T U.time f l] with t hr hc hf hec hef
    exact hr.trans (hc.trans ((congrArg J (hec.trans hef.symm)).trans hf.symm))
  have hdelta := hX.2.2 Q U hQ hU j l hs gc
  change Pf (R gc - Wf) - R (Pc (gc - Wc)) = Pf (R gc) - R (Pc gc) at hdelta
  have hfine : Pf gf = J.compLp Hf :=
    heatTemporalProjectLoadOnSlab_pivot_internal n₂ Ω T U.time k.val f l
  have hcoarse : Pc gc = J.compLp Hc :=
    heatTemporalProjectLoadOnSlab_pivot_internal n₂ Ω T Q.time k.val f j
  rw [hR, hfine, hcoarse] at hdelta
  exact hdelta

end SpaceTimeOptimality.Optimality
