module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialStageInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialFamilyAmbientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientContinuousTraceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqAeOnIntervalInternal

/-! Every actual homogeneous planar polynomial stage determines a unique
genuine weak heat field, and the field determines its complete family. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The physical global L² value determines every polynomial coefficient
of its slab representatives. No prescribed degree or selected solver is used. -/
theorem TimePartition.planeNVBPolynomialFamily_unique_of_value_internal
    (I : TimePartition T) (v : Lp V₂ 2 μT)
    (P Q : Fin I.slabCount → PolynomialModule ℝ V₂)
    (hP : ∀ i, ⇑v =ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t (P i))
    (hQ : ∀ i, ⇑v =ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t (Q i)) :
    P = Q := by
  funext i
  exact heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal (P i) (Q i)
    (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    ((hP i).symm.trans (hQ i))

/-- Every family in the literal homogeneous stage space is represented by
one and only one genuine weak heat field, with its actual initial H trace zero. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousTrialStage_weakGraph_existsUnique_internal
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m})
    (P : Q.homogeneousTrialStageInternal p k) :
    ∃! z : HeatWeakTimeGraphInternal n₂ Ω T,
      (∀ i, (show Lp V₂ 2 μT from z.val) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t (P.val i)) ∧
      heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T z = 0 := by
  have hP := (Q.mem_homogeneousTrialStageInternal_iff p k P.val).mp P.property
  have assembled := Q.time.planeNVBPolynomialFamily_ambient_existsUnique_internal
    P.val hP.2.2.2.1
  let w := assembled.choose.1
  let X := assembled.choose.2
  have hw := assembled.choose_spec.1
  let z := heatAmbientAsWeakGraphInternal n₂ Ω T X
  have hvalue : ∀ i, (show Lp V₂ 2 μT from z.val) =ᵐ[volume.restrict (Q.time.slab i)]
      fun t => PolynomialModule.eval t (P.val i) := by
    intro i
    have hμ : volume.restrict (Q.time.slab i) ≤ μT := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
      exact heatTimeSlabMeasure_le_global_internal T Q.time i
    filter_upwards [hw.2.1.filter_mono (ae_mono hμ),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hv ht
    have hcc : t ∈ Icc 0 T.val :=
      ⟨(by rw [← Q.time.cut_zero];
           exact (Q.time.cut_strictMono.monotone (Fin.zero_le _)).trans ht.1.le),
        (by rw [← Q.time.cut_last];
            exact ht.2.trans (Q.time.cut_strictMono.monotone (Fin.le_last _)))⟩
    have hlocal := hw.1 i t ⟨ht.1.le, ht.2⟩ hcc
    have hv' : (show Lp V₂ 2 μT from z.val) t = w ⟨t, hcc⟩ := by
      change (show Lp V₂ 2 μT from X.val.1) t = w ⟨t, hcc⟩
      change (show Lp V₂ 2 μT from X.val.1) t =
        w (projIcc 0 T.val T.property.le t) at hv
      simpa only [projIcc_of_mem _ hcc] using hv
    exact hv'.trans hlocal
  have hzero : w ⟨0, le_rfl, T.property.le⟩ = 0 := by
    let i : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
    have hi : Q.time.cut i.castSucc = 0 := Q.time.cut_zero
    have ht : 0 ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := by
      rw [hi]
      exact ⟨le_rfl, (hi ▸ Q.time.cut_strictMono i.castSucc_lt_succ).le⟩
    have hinit : PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i) = 0 :=
      hP.2.2.2.2
    rw [hi] at hinit
    exact (hw.1 i 0 ht ⟨le_rfl, T.property.le⟩).trans hinit
  have htrace : heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T z = 0 := by
    rw [heatAmbient_trace_of_continuous_value_internal n₂ Ω T X w hw.2.1, hzero]
    rfl
  refine ⟨z, ⟨hvalue, htrace⟩, ?_⟩
  intro y hy
  apply Subtype.ext
  apply Lp.ext
  have hlocal : ∀ i, (show Lp V₂ 2 μT from y.val) =ᵐ[volume.restrict (Q.time.slab i)]
      (show Lp V₂ 2 μT from z.val) := fun i => (hy.1 i).trans (hvalue i).symm
  have hglobal : (show Lp V₂ 2 μT from y.val) =ᵐ[volume.restrict (Ioc 0 T.val)]
      (show Lp V₂ 2 μT from z.val) := by
    rw [← Q.time.iUnion_slab_eq_Ioc]
    exact (ae_eq_restrict_iUnion_iff (μ := volume) Q.time.slab _ _).mpr hlocal
  rwa [← restrict_Ioo_eq_restrict_Ioc] at hglobal

end SpaceTimeOptimality.Optimality
