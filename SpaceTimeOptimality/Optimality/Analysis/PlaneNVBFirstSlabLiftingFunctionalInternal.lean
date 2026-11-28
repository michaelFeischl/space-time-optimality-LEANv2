module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingAmbientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAffineTrialFunctionalInternal

/-! A single dual functional from the actual common initial lift is
affine on every reachable time mesh and is exactly reproduced by projection. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The physical functional of the one common initial-data ramp is reproduced
by every actual degree-k slab projection. Its X field and hence its functional
are selected before the reachable mesh, not separately on each mesh. -/
theorem PlaneNVBSpaceTimeMeshV2.firstSlabRamp_functional_internal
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
      ∀ (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
        Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q →
        ∃ F : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialH10Dual n₂ Ω),
          (∀ q m, 1 < m → (F q).coeff m = 0) ∧
          (∀ q, ⇑G =ᵐ[volume.restrict (Q.time.slab q)] fun t => PolynomialModule.eval t (F q)) ∧
          ∀ q : Fin Q.time.slabCount,
            let hlo : 0 ≤ Q.time.cut q.castSucc := by
              rw [← Q.time.cut_zero]
              exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
            let hhi : Q.time.cut q.succ ≤ T.val := by
              rw [← Q.time.cut_last]
              exact Q.time.cut_strictMono.monotone (Fin.le_last _)
            let g := heatSubintervalL2RestrictInternal hlo hhi G
            heatHilbertSlabPolynomialProjection_internal k.val (Q.time.cut q.castSucc)
              (Q.time.cut q.succ) (Q.time.cut_strictMono q.castSucc_lt_succ) g = g := by
  classical
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro b A
  have lift := P.firstSlabRamp_ambient_internal k p x hx
  let X := lift.choose
  have properties := lift.choose_spec
  refine ⟨X, properties.1, properties.2.1, ?_⟩
  intro G Q reach
  have stage := properties.2.2 Q reach
  let L := stage.choose
  have hL := stage.choose_spec
  have hv : ∀ q, (show Lp V₂ 2 μT from X.val.1) =ᵐ[volume.restrict (Q.time.slab q)]
      fun t => PolynomialModule.eval t (L q) := by
    intro q
    have hμ : volume.restrict (Q.time.slab q) ≤ μT := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time q]
      exact heatTimeSlabMeasure_le_global_internal T Q.time q
    filter_upwards [properties.1.filter_mono (ae_mono hμ),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht htime
    exact ht.trans (hL.2.2.2.1 q t ⟨htime.1.le, htime.2⟩).symm
  have functional := heatAffineTrialFunctional_polynomial_internal n₂ Ω T Q.time X L
    hL.1 hv hL.2.2.2.2
  let F := functional.choose
  have hF := functional.choose_spec
  refine ⟨F, hF.1, hF.2, ?_⟩
  intro q hlo hhi g
  apply heatHilbertSlabPolynomialProjection_eq_self_of_ae_internal k.val _ _
    (Q.time.cut_strictMono q.castSucc_lt_succ) (F q)
    (fun m hm => hF.1 q m (by have := k.property; omega)) g
  have hμ : volume.restrict (Ioo (Q.time.cut q.castSucc) (Q.time.cut q.succ)) ≤
      volume.restrict (Q.time.slab q) :=
    Measure.restrict_mono_set volume Ioo_subset_Ioc_self
  exact (heatSubintervalL2RestrictInternal_ae hlo hhi G).trans
    ((hF.2 q).filter_mono (ae_mono hμ))

end SpaceTimeOptimality.Optimality
