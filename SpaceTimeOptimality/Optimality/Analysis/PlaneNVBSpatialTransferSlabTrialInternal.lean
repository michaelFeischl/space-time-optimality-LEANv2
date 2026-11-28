module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferGluedTrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCandidateCoreResidualVolumeInternal

/-! The actual corrected candidate polynomial has a unique representation
in the literal source slab space used by the estimator. -/

public section
open Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem liftPolynomial {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (P : PolynomialModule ℝ E)
    (h : ∀ t : ℝ,PolynomialModule.eval t P∈S) :
    ∃ Q : PolynomialModule ℝ S,PolynomialModule.map ℝ S.subtype Q=P := by
  have hc := heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S P 0 1 zero_lt_one
    (fun t _ => h t)
  let Q : PolynomialModule ℝ S := .ofCoeff ℝ {
    support := P.coeff.support
    toFun := fun n => ⟨P.coeff n,hc n⟩
    mem_support_toFun := by
      intro n
      rw [Finsupp.mem_support_iff]
      exact ⟨fun hn he => hn (congrArg (fun v : S => v.val) he),fun hn he => hn (Subtype.ext he)⟩ }
  refine ⟨Q,?_⟩
  apply PolynomialModule.coeff_injective
  ext n
  rfl

/-- Every actual endpoint-corrected candidate on the three-neighbor mesh
belongs to Y_I, with its true reduced outgoing value and no left constraint.
The FE polynomial representing it is unique coefficient by coefficient. -/
theorem PlaneNVBSpaceTimeMeshV2.localCorrected_existsUnique_slabTrial_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin M.time.slabCount)
    (W : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (hW : ∀ n,k.val<n → W.coeff n=0) :
    ∃! B : planeNVBSlabFETrialInternal M.time M.neighborOverlayInternal.spatial p k i,
      PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (M.neighborOverlayInternal.spatial i)).subtype B.val =
          M.localCorrectedPolynomialInternal p i W := by
  let U := M.neighborOverlayInternal
  let S := planeNVBConformingFESubmoduleInternal p (U.spatial i)
  let P := M.localCorrectedPolynomialInternal p i W
  have spec := planeNVBSpatialTransferEndpointTrial_spec_internal
    (M.spatial (overlayPrevIndex i)) (M.spatial i) (M.spatial (overlayNextIndex i)) p
    (M.time.cut i.castSucc) (M.time.cut i.succ) (M.time.cut_strictMono i.castSucc_lt_succ)
    k.val (by omega) W hW
  have hval : ∀ t : ℝ,PolynomialModule.eval t P∈S := spec.2.1
  obtain ⟨Q,hQ⟩ := liftPolynomial S P hval
  have ev (t : ℝ) : (PolynomialModule.eval t Q).val=PolynomialModule.eval t P :=
    (PolynomialModule.eval_map ℝ S.subtype Q t).symm.trans (congrArg (PolynomialModule.eval t) hQ)
  have degree (n : ℕ) (hn : k.val<n) : Q.coeff n=0 := by
    apply Subtype.ext
    have he := congrArg (fun R : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) => R.coeff n) hQ
    exact he.trans (spec.1 n hn)
  have endpoint : (PolynomialModule.eval (M.time.cut i.succ) Q).val∈
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal M.time U.spatial i) := by
    rw [ev,show PolynomialModule.eval (M.time.cut i.succ) P=_ from spec.2.2.2]
    exact M.localRightPair_reducedFE_internal p i
      ((((M.spatial i).overlay (M.spatial (overlayNextIndex i))).massProjectorInternal p _).property)
  let B : planeNVBSlabFETrialInternal M.time U.spatial p k i := ⟨Q,degree,endpoint⟩
  refine ⟨B,hQ,?_⟩
  intro D hD
  apply Subtype.ext
  apply PolynomialModule.coeff_injective
  ext n
  exact congrArg (fun R : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) => R.coeff n)
    (hD.trans hQ.symm)

/-- The unchanged core FE polynomial also belongs to the candidate Y_I.
Its outgoing condition follows from the actual three-neighbor geometry. -/
theorem PlaneNVBSpaceTimeMeshV2.corePolynomial_mem_candidateSlabTrial_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin M.time.slabCount)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (M.spatial i)))
    (hB : ∀ n,k.val<n → B.coeff n=0) :
    PolynomialModule.map ℝ
      ((M.spatial i).coreFEInclusion_internal (M.neighborOverlayInternal.spatial i)
        (M.core_refines_neighborOverlay_internal i) p) B ∈
      planeNVBSlabFETrialInternal M.time M.neighborOverlayInternal.spatial p k i := by
  let A := (M.spatial i).coreFEInclusion_internal (M.neighborOverlayInternal.spatial i)
    (M.core_refines_neighborOverlay_internal i) p
  refine ⟨?_,?_⟩
  · intro n hn
    change A (B.coeff n)=0
    rw [hB n hn,map_zero]
  · have ev := PolynomialModule.eval_map ℝ A B (M.time.cut i.succ)
    change (PolynomialModule.eval (M.time.cut i.succ) (PolynomialModule.map ℝ A B)).val∈_
    have he : (PolynomialModule.eval (M.time.cut i.succ) (PolynomialModule.map ℝ A B)).val =
        (PolynomialModule.eval (M.time.cut i.succ) B).val :=
      congrArg (fun v : planeNVBConformingFESubmoduleInternal p (M.neighborOverlayInternal.spatial i) => v.val) ev
    have endpoint := M.localRightPair_reducedFE_internal p i
      (((M.spatial i).localOverlayFESubmodule_internal (M.spatial (overlayNextIndex i)) p).1
        (PolynomialModule.eval (M.time.cut i.succ) B).property)
    exact he.symm ▸ endpoint

end SpaceTimeOptimality.Optimality
