module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEInteriorDerivativeJumpInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellLaplacianLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab

/-! The signed derivative jump of an actual one-dimensional trial at an
interior point face, as an element of L² on its physical time slab. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})

section FixedMesh

variable (p : {q : ℕ // 1 ≤ q})

/-- The signed interior jump of a spatial FE function is a bounded linear
functional on its fixed conforming mesh. The convention is left minus right. -/
noncomputable def oneDimFEFaceJumpContinuousLinearInternal
    (M : OneDimForestMesh domain rootCount) (x : {y : ℝ // y ∈ M.interiorFaceCoordinates}) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    oneDimConformingFESpaceSubmodule domain rootCount p M →L[ℝ] ℝ := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let S := oneDimConformingFESpaceSubmodule domain rootCount p M
  letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain rootCount p M
  let h (u : S) := oneDimFE_interiorDerivativeJump_existsUnique domain rootCount p M u.val
    (oneDimFE_submodule_mem_internal domain rootCount p M u) x
  let o := (oneDimInteriorFace_owner_existsUnique domain rootCount M x.val).mp x.property
  let l := o.choose.1
  let r := o.choose.2
  have hl : l ∈ M.cells := o.choose_spec.1.1
  have hr : r ∈ M.cells := o.choose_spec.1.2.1
  have hlx : l.right = x.val := o.choose_spec.1.2.2.1
  have hrx : r.left = x.val := o.choose_spec.1.2.2.2
  let trace (T : {c : SpatialInterval // c ∈ M.cells}) : S →ₗ[ℝ] ℝ :=
    (Polynomial.leval x.val).comp (Polynomial.derivative.comp
      ((degreeLT ℝ (p.val + 1)).subtype.comp (oneDimFECellPolynomialLinearInternal domain rootCount p M T)))
  let B := trace ⟨l,hl⟩ - trace ⟨r,hr⟩
  have hB (u : S) : (h u).choose = B u := (h u).choose_spec.1 ⟨l,hl⟩ ⟨r,hr⟩ hlx hrx
  let J : S →ₗ[ℝ] ℝ := {
    toFun := fun u => (h u).choose
    map_add' := fun u v => by rw [hB, hB, hB, map_add]
    map_smul' := fun c u => by rw [hB, hB, map_smul]; rfl
  }
  exact J.toContinuousLinearMap

/-- The fixed-mesh jump uses the derivatives of the unique physical
polynomials of the two incident cells. -/
theorem oneDimFEFaceJumpContinuousLinearInternal_apply
    (M : OneDimForestMesh domain rootCount) (x : {y : ℝ // y ∈ M.interiorFaceCoordinates})
    (u : oneDimConformingFESpaceSubmodule domain rootCount p M)
    (L R : {c : SpatialInterval // c ∈ M.cells}) (hL : L.val.right = x.val) (hR : R.val.left = x.val) :
    oneDimFEFaceJumpContinuousLinearInternal domain rootCount p M x u =
      (oneDimFECellPolynomialLinearInternal domain rootCount p M L u).val.derivative.eval x.val -
      (oneDimFECellPolynomialLinearInternal domain rootCount p M R u).val.derivative.eval x.val := by
  exact (oneDimFE_interiorDerivativeJump_existsUnique domain rootCount p M u.val
    (oneDimFE_submodule_mem_internal domain rootCount p M u) x).choose_spec.1 L R hL hR

end FixedMesh

variable (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) (x : {y : ℝ // y ∈ (Q.spatial i).interiorFaceCoordinates})

/-- Exactly one L² time class gives the physical jump of the actual trial
slices on the half-open slab. -/
theorem oneDimRadauFaceJumpOnSlab_existsUnique_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∃! J : Lp ℝ 2 (volume.restrict (Q.time.slab i)),
      ∀ᵐ t ∂(volume.restrict (Q.time.slab i)), ∀ ht : t ∈ Q.time.slab i,
        ∃ w : oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i),
          w.val = oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
            ⟨t, oneDimSlab_mem_global_internal Q i ⟨t, ht⟩⟩ ∧
          J t = oneDimFEFaceJumpContinuousLinearInternal domain rootCount p (Q.spatial i) x w := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let S := oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)
  let jump := oneDimFEFaceJumpContinuousLinearInternal domain rootCount p (Q.spatial i) x
  obtain ⟨P, ⟨_, hFE, hrep⟩, _⟩ :=
    oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain rootCount tEnd Q p k u i
  have hcoeff : ∀ m, P.coeff m ∈ S := by
    apply heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S P
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
    intro t ht
    change PolynomialModule.eval t P ∈ (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i) : Set _)
    rw [oneDimConformingFESpaceSubmodule_coe]
    exact hFE t ⟨ht.1, ht.2.le⟩
  let W (t : ℝ) : S := ⟨PolynomialModule.eval t P,
    heatPolynomialModule_eval_mem_submodule_internal S P hcoeff t⟩
  let F (t : ℝ) := jump (W t)
  have hcont : Continuous F :=
    jump.continuous.comp ((heatTemporalPolynomial_eval_continuous_internal P).subtype_mk _)
  have hmem : MemLp F 2 (volume.restrict (Q.time.slab i)) := by
    apply (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
    exact ((hcont.pow 2).continuousOn.integrableOn_compact (isCompact_Icc
      (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ))).mono_set Ioc_subset_Icc_self
  refine ⟨hmem.toLp F, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with t htF
    intro ht
    exact ⟨W t, (hrep t ⟨ht.1.le, ht.2⟩ _).symm, htF⟩
  · intro J hJ
    apply Lp.ext
    filter_upwards [hJ, hmem.coeFn_toLp, ae_restrict_mem
      (measurableSet_Ioc (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ))] with t htJ htF ht
    obtain ⟨w, hw, hj⟩ := htJ ht
    have hw' : w = W t := Subtype.ext (hw.trans (hrep t ⟨ht.1.le, ht.2⟩ _))
    exact hj.trans ((congrArg (fun v : S => jump v) hw').trans htF.symm)

/-- The oriented scalar jump on the given face of the physical time slab. -/
noncomputable def oneDimRadauFaceJumpOnSlabInternal : Lp ℝ 2 (volume.restrict (Q.time.slab i)) :=
  (oneDimRadauFaceJumpOnSlab_existsUnique_internal domain rootCount tEnd Q p k u i x).choose

/-- A change of orientation interchanges the two derivative traces and
negates the jump. Both formulas hold in the physical time measure. -/
theorem oneDimRadauFaceJumpOnSlabInternal_ae
    (L R : {c : SpatialInterval // c ∈ (Q.spatial i).cells})
    (hL : L.val.right = x.val) (hR : R.val.left = x.val) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    let J := oneDimRadauFaceJumpOnSlabInternal domain rootCount tEnd Q p k u i x
    ∀ᵐ t ∂(volume.restrict (Q.time.slab i)), ∀ ht : t ∈ Q.time.slab i,
      ∃ w : oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i),
        w.val = oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
          ⟨t, oneDimSlab_mem_global_internal Q i ⟨t, ht⟩⟩ ∧
        (let l := (oneDimFECellPolynomialLinearInternal domain rootCount p _ L w).val.derivative.eval x.val
         let r := (oneDimFECellPolynomialLinearInternal domain rootCount p _ R w).val.derivative.eval x.val
         J t = l - r ∧ (-J) t = r - l) := by
  let J := oneDimRadauFaceJumpOnSlabInternal domain rootCount tEnd Q p k u i x
  have hJ := (oneDimRadauFaceJumpOnSlab_existsUnique_internal domain rootCount tEnd Q p k u i x).choose_spec.1
  filter_upwards [hJ, Lp.coeFn_neg J] with t h htneg
  intro ht
  obtain ⟨w, hw, hv⟩ := h ht
  have he := hv.trans (oneDimFEFaceJumpContinuousLinearInternal_apply domain rootCount p _ x w L R hL hR)
  refine ⟨w, hw, he, ?_⟩
  change (-J) t = _
  rw [htneg, Pi.neg_apply]
  exact (congrArg Neg.neg he).trans (neg_sub _ _)

/-- Both face-jump squared norms in the indicator are invariant under
reversing the unit normal, including after the actual endpoint projection. -/
theorem oneDimRadauFaceJumpOnSlabInternal_sq_norm_reverse :
    let J := oneDimRadauFaceJumpOnSlabInternal domain rootCount tEnd Q p k u i x
    let E := Q.time.endpointComplementProjection i k.val ℝ
    ‖-J‖ ^ 2 = ‖J‖ ^ 2 ∧ ‖E (-J)‖ ^ 2 = ‖E J‖ ^ 2 := by
  simp

end SpaceTimeOptimality.Optimality
