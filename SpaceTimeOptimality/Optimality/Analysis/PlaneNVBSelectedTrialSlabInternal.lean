module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFullTrialRefinementInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageSlabTrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrialInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialAmbientInternal

/-! The selected planar Radau solution has a unique full polynomial trial
representation. Its canonical physical slab lifts are exactly the existing
selected finite-element polynomials, with their reduced outgoing traces. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

/-- The actual selected ambient field and whole selected polynomial family
have exactly one common full-trial representative, with the original data. -/
theorem PlaneNVBSpaceTimeMeshV2.selectedAmbient_existsUnique_fullTrial_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    ∃! S : Q.trialStageInternal p ⟨j + 2, Nat.le_add_left 2 j⟩,
      S.val = (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose ∧
      (Q.trialStageAmbientInternal p ⟨j + 2, Nat.le_add_left 2 j⟩ S).2 =
        planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f := by
  let k : {q : ℕ // 2 ≤ q} := ⟨j + 2, Nat.le_add_left 2 j⟩
  let u := planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f
  obtain ⟨S, hS, _⟩ := Q.selectedAmbient_fullTrial_internal p k x hx f
  have hSu : (Q.trialStageAmbientInternal p k S).2 = u := by
    simpa only [k, Nat.add_sub_cancel] using hS
  let solve := planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f
  let P := solve.choose
  have hP := solve.choose_spec.1
  let cont := heatPhysicalProjectedTime_continuousRepresentative_internal
    ⟨2, Nat.zero_lt_succ 1⟩ Ω Q.time j _ _ x f P hP
  let ambient := heatPhysicalProjectedTime_ambient_existsUnique_internal
    ⟨2, Nat.zero_lt_succ 1⟩ Ω Q.time j _ _ x f P hP
  have hu : (show Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)) from u.val.1) =ᵐ[volume.restrict (Ioo 0 T.val)]
      fun t => cont.choose (projIcc 0 T.val T.property.le t) := ambient.choose_spec.1.1
  have selectedValues (i : Fin Q.time.slabCount) :
      (show Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)) from u.val.1) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t (P i) := by
    have hμ := Q.time.radauAdjoint_slab_measure_le_global_internal i
    filter_upwards [hu.filter_mono (ae_mono hμ),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hv ht
    have hcc : t ∈ Icc 0 T.val :=
      ⟨(by rw [← Q.time.cut_zero]
           exact (Q.time.cut_strictMono.monotone (Fin.zero_le _)).trans ht.1.le),
        (by rw [← Q.time.cut_last]
            exact ht.2.trans (Q.time.cut_strictMono.monotone (Fin.le_last _)))⟩
    have hv' : (show Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)) from u.val.1) t = cont.choose ⟨t, hcc⟩ := by
      simpa only [projIcc_of_mem _ hcc] using hv
    exact hv'.trans (cont.choose_spec.1 i t ⟨ht.1.le, ht.2⟩ hcc)
  have trialValues (i : Fin Q.time.slabCount) :
      (show Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)) from u.val.1) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t (S.val i) := by
    have h := Q.trialStageAmbient_value_slab_internal p k S i
    rw [hSu] at h
    exact h
  have family : S.val = P :=
    Q.time.planeNVBPolynomialFamily_unique_of_value_internal _ S.val P
      trialValues selectedValues
  refine ⟨S, ⟨family, hSu⟩, ?_⟩
  intro R hR
  exact Subtype.ext (hR.1.trans family.symm)

/-- The canonical unique physical slab lift of the selected full trial is
exactly the selected FE-coefficient polynomial, not merely its nodal values. -/
theorem PlaneNVBSpaceTimeMeshV2.selectedFullTrial_slabLift_eq_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    let S := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
    ∀ i : Fin Q.time.slabCount,
      (Q.trialStage_existsUnique_slabTrial_internal p
        ⟨j + 2, Nat.le_add_left 2 j⟩ S i).choose =
      (⟨planeNVBProjectedTimeFELiftInternal Q.time Q.spatial j p x hx f i,
        planeNVBProjectedTimeFELift_mem_slabTrial_internal Q.time Q.spatial p i j x hx f⟩ :
        planeNVBSlabFETrialInternal Q.time Q.spatial p ⟨j + 2, Nat.le_add_left 2 j⟩ i) := by
  intro S i
  let W : planeNVBSlabFETrialInternal Q.time Q.spatial p ⟨j + 2, Nat.le_add_left 2 j⟩ i :=
    ⟨planeNVBProjectedTimeFELiftInternal Q.time Q.spatial j p x hx f i,
      planeNVBProjectedTimeFELift_mem_slabTrial_internal Q.time Q.spatial p i j x hx f⟩
  have family := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.1
  have hW : PolynomialModule.map ℝ
      (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).subtype W.val = S.val i := by
    have hp : PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).subtype W.val =
        (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose i := by
      apply PolynomialModule.coeff_injective
      ext m
      rfl
    exact hp.trans (congrFun family i).symm
  exact ((Q.trialStage_existsUnique_slabTrial_internal p
    ⟨j + 2, Nat.le_add_left 2 j⟩ S i).choose_spec.2 W hW).symm

end SpaceTimeOptimality.Optimality
