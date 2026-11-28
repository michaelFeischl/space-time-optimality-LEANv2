module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousGalerkinPairDimensionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqAeOnIntervalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabGluingInternal

/-! The actual planar ordinary Radau test is one global L²(V) class with
independent degree-(k−1) active-FE polynomials and reduced outgoing traces. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

private theorem slab_le (I : TimePartition T) (i : Fin I.slabCount) :
    volume.restrict (I.slab i) ≤ μT := by
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
  exact heatTimeSlabMeasure_le_global_internal T I i

/-- One global L²(V) class, with a source degree-(k−1) active-FE polynomial
representative on each actual slab and reduced FE outgoing value. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.radauOrdinaryTestSpaceInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) : Submodule ℝ (Lp V₂ 2 μT) where
  carrier := {u | ∀ i : Fin Q.time.slabCount,
    ∃ ψ : Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i,
      (u : ℝ → V₂) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t ψ.val}
  zero_mem' := by
    intro i
    refine ⟨0,?_⟩
    exact ((Lp.coeFn_zero V₂ 2 μT).filter_mono (ae_mono (slab_le Q.time i))).trans
      (Filter.Eventually.of_forall fun t => (map_zero (PolynomialModule.eval t)).symm)
  add_mem' := by
    intro u v hu hv i
    obtain ⟨ψ,hψ⟩ := hu i
    obtain ⟨χ,hχ⟩ := hv i
    refine ⟨ψ+χ,?_⟩
    filter_upwards [(Lp.coeFn_add u v).filter_mono (ae_mono (slab_le Q.time i)),
      hψ,hχ] with t he hp hq
    exact he.trans ((congrArg₂ (· + ·) hp hq).trans
      (map_add (PolynomialModule.eval t) ψ.val χ.val).symm)
  smul_mem' := by
    intro c u hu i
    obtain ⟨ψ,hψ⟩ := hu i
    refine ⟨c • ψ,?_⟩
    filter_upwards [(Lp.coeFn_smul c u).filter_mono (ae_mono (slab_le Q.time i)),
      hψ] with t he hp
    exact he.trans ((congrArg (c • ·) hp).trans
      (map_smul (PolynomialModule.eval t) c ψ.val).symm)

/-- The ordinary test's polynomial representative is unique on every
positive-length physical Ioc slab. -/
theorem PlaneNVBSpaceTimeMeshV2.radauOrdinary_polynomial_existsUnique_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : Q.radauOrdinaryTestSpaceInternal p k) (i : Fin Q.time.slabCount) :
    ∃! ψ : Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i,
      (u.val : ℝ → V₂) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t ψ.val := by
  obtain ⟨ψ,hψ⟩ := u.property i
  refine ⟨ψ,hψ,?_⟩
  intro χ hχ
  exact Subtype.ext (heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal χ.val ψ.val _ _
    (Q.time.cut_strictMono i.castSucc_lt_succ) (hχ.symm.trans hψ))

/-- Any independent actual planar test-polynomial family glues to exactly
one global L²(V) class in the ordinary test submodule. -/
theorem PlaneNVBSpaceTimeMeshV2.radauOrdinary_family_existsUnique_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (ψ : (i : Fin Q.time.slabCount) →
      Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i) :
    ∃! u : Q.radauOrdinaryTestSpaceInternal p k,
      ∀ i, (u.val : ℝ → V₂) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t (ψ i).val := by
  let f (i : Fin Q.time.slabCount) (t : ℝ) := PolynomialModule.eval t (ψ i).val
  have hL (i) : MemLp (f i) 2 (volume.restrict (Q.time.slab i)) :=
    heatPolynomialModule_eval_memLp_Ioc_internal (ψ i).val _ _
      (Q.time.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨z,hz,huniq⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T Q.time
    (fun i => (hL i).toLp (f i))
  have rep (i) : (z : ℝ → V₂)=ᵐ[volume.restrict (Q.time.slab i)] f i :=
    (MemLp.toLp_eq_toLp_iff ..).mp (hz i)
  let u : Q.radauOrdinaryTestSpaceInternal p k := ⟨z,fun i => ⟨ψ i,rep i⟩⟩
  refine ⟨u,rep,fun v hv => Subtype.ext ?_⟩
  exact huniq v.val (fun i => (MemLp.toLp_eq_toLp_iff ..).mpr (hv i))

/-- The global ordinary test and its complete independent polynomial family
are equivalently characterized by the same actual-slab L² restrictions. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.radauOrdinaryFamilyEquivInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Q.radauOrdinaryTestSpaceInternal p k ≃
      ((i : Fin Q.time.slabCount) →
        Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
          (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
          (fun i => planeNVBConformingFESubmoduleInternal p
            (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i) where
  toFun u i := (Q.radauOrdinary_polynomial_existsUnique_internal p k u i).choose
  invFun ψ := (Q.radauOrdinary_family_existsUnique_internal p k ψ).choose
  left_inv u := by
    apply Eq.symm
    apply (Q.radauOrdinary_family_existsUnique_internal p k _).choose_spec.2
    exact fun i => (Q.radauOrdinary_polynomial_existsUnique_internal p k u i).choose_spec.1
  right_inv ψ := by
    funext i
    apply Eq.symm
    apply (Q.radauOrdinary_polynomial_existsUnique_internal p k _ i).choose_spec.2
    exact (Q.radauOrdinary_family_existsUnique_internal p k ψ).choose_spec.1 i

/-- The source ordinary and alternate actual planar test spaces are in
bijective correspondence through the same independent polynomial family. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.radauOrdinaryAlternateEquivInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Q.radauOrdinaryTestSpaceInternal p k ≃
      Q.time.radauAdjointTestSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) :=
  (Q.radauOrdinaryFamilyEquivInternal p k).trans
    (Q.time.radauAdjointTestFamilyEquivInternal (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i))).toEquiv

/-- One degree-only constant controls the global alternate image in the
actual L²(0,T;V) norm on every planar comparison mesh. -/
theorem PlaneNVBSpaceTimeMeshV2.radauOrdinaryAlternate_norm_le_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : Q.radauOrdinaryTestSpaceInternal p k) :
    ‖(Q.radauOrdinaryAlternateEquivInternal p k u).val‖ ≤
      heatRadauAdjointOperatorBoundInternal (k.val-2) * ‖u.val‖ := by
  let ψ := Q.radauOrdinaryFamilyEquivInternal p k u
  apply Q.time.radauAdjointTest_global_norm_le_internal (k.val-2) u.val _
    (fun i => (ψ i).val)
  · exact fun i => (ψ i).property.1
  · exact fun i => (Q.radauOrdinary_polynomial_existsUnique_internal p k u i).choose_spec.1
  · exact fun i => Q.time.radauAdjointFamilyImage_ae_internal (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ψ i

end SpaceTimeOptimality.Optimality
