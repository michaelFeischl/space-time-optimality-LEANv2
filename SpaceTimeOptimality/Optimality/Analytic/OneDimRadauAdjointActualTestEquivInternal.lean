module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceEquivInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauAdjointNestingInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestRHS

/-! The alternate-test bijection of the manuscript on the actual ordinary
1D global D(Q) carrier, with its uniform global physical Bochner norm bound. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "V₁" => SpatialH10 (Subtype.mk 1 Nat.zero_lt_one) domain.openDomain
local notation "Test" => OneDimRadauTestRHS domain roots T Q p k
local notation "S" => oneDimConformingFESpaceSubmodule domain roots p

/-- The polynomial of an ordinary global D(Q) test is unique as a physical
polynomial on each positive-length slab. -/
theorem oneDimRadauAdjoint_ordinaryPolynomial_unique_internal (u : Test) (i : Fin Q.time.slabCount) :
    ∃! ψ : Q.time.radauAdjointTestPolynomialSpaceInternal (k.val-2) (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i)) i,
      (u.val : ℝ → V₁) =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t ψ.val := by
  obtain ⟨A,hd,hval,he,hend⟩ := u.property i
  have hFE {M : OneDimForestMesh domain roots} {v : V₁} (h : v∈oneDimConformingFESpace domain roots p M) : v∈S M := by
    change v∈(S M : Set V₁); rwa [oneDimConformingFESpaceSubmodule_coe]
  have hm : A∈Q.time.radauAdjointTestPolynomialSpaceInternal (k.val-2) (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i)) i :=
    ⟨fun n hn => hd n (by have := k.property; omega),fun t ht => hFE (hval t ht),hFE hend⟩
  have ha : (u.val : ℝ → V₁) =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t A :=
    (MemLp.toLp_eq_toLp_iff ..).mp he
  refine ⟨⟨A,hm⟩,ha,?_⟩
  intro ψ hψ
  exact Subtype.ext (heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal ψ.val A _ _
    (Q.time.cut_strictMono i.castSucc_lt_succ) (hψ.symm.trans ha))

/-- Arbitrary legal test polynomials on the slabs glue to one and only one
genuine member of the original global D(Q) test carrier. -/
theorem oneDimRadauAdjoint_ordinaryFamily_glue_internal
    (ψ : (i : Fin Q.time.slabCount) → Q.time.radauAdjointTestPolynomialSpaceInternal (k.val-2)
      (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i)) i) :
    ∃! u : Test, ∀ i, (u.val : ℝ → V₁) =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t (ψ i).val := by
  let f (i : Fin Q.time.slabCount) (t : ℝ) := PolynomialModule.eval t (ψ i).val
  have hL (i) : MemLp (f i) 2 (volume.restrict (Q.time.slab i)) :=
    heatPolynomialModule_eval_memLp_Ioc_internal (ψ i).val _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨z,hz,huniq⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T Q.time (fun i => (hL i).toLp (f i))
  have hFE {M : OneDimForestMesh domain roots} {v : V₁} (h : v∈S M) : v∈oneDimConformingFESpace domain roots p M := by
    change v∈(S M : Set V₁) at h; rwa [oneDimConformingFESpaceSubmodule_coe] at h
  have rep (i) : (z : ℝ → V₁)=ᵐ[volume.restrict (Q.time.slab i)] f i := (MemLp.toLp_eq_toLp_iff ..).mp (hz i)
  let u : Test := ⟨z,fun i => ⟨(ψ i).val,fun n hn => (ψ i).property.1 n (by have := k.property; omega),
    fun t ht => hFE ((ψ i).property.2.1 t ht),hz i,hFE (ψ i).property.2.2⟩⟩
  refine ⟨u,rep,fun v hv => Subtype.ext ?_⟩
  exact huniq v.val (fun i => (MemLp.toLp_eq_toLp_iff ..).mpr (hv i))

/-- The bijection from the actual ordinary test space to its legal
slab-polynomial family has both directions fixed by equality of L² restrictions. -/
noncomputable def oneDimRadauAdjointOrdinaryFamilyEquivInternal :
    Test ≃ ((i : Fin Q.time.slabCount) → Q.time.radauAdjointTestPolynomialSpaceInternal (k.val-2)
      (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i)) i) where
  toFun u i := (oneDimRadauAdjoint_ordinaryPolynomial_unique_internal Q p k u i).choose
  invFun ψ := (oneDimRadauAdjoint_ordinaryFamily_glue_internal Q p k ψ).choose
  left_inv u := by
    apply Eq.symm
    apply (oneDimRadauAdjoint_ordinaryFamily_glue_internal Q p k _).choose_spec.2
    exact fun i => (oneDimRadauAdjoint_ordinaryPolynomial_unique_internal Q p k u i).choose_spec.1
  right_inv ψ := by
    funext i
    apply Eq.symm
    apply (oneDimRadauAdjoint_ordinaryPolynomial_unique_internal Q p k _ i).choose_spec.2
    exact (oneDimRadauAdjoint_ordinaryFamily_glue_internal Q p k ψ).choose_spec.1 i

/-- The manuscript's bijection between the two actual global test spaces. -/
noncomputable def oneDimRadauAdjointTestEquivInternal : Test ≃ Q.radauAdjointTestSpaceInternal p k :=
  (oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k).trans (Q.time.radauAdjointTestFamilyEquivInternal
    (k.val-2) (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i))).toEquiv

/-- A single degree-only constant bounds the actual global alternate image
in L²(0,T;H¹₀) for every ordinary model test and every physical comparison mesh. -/
theorem oneDimRadauAdjointTestEquiv_norm_le_internal (u : Test) :
    ‖(oneDimRadauAdjointTestEquivInternal Q p k u).val‖≤heatRadauAdjointOperatorBoundInternal (k.val-2)*‖u.val‖ := by
  let ψ := oneDimRadauAdjointOrdinaryFamilyEquivInternal Q p k u
  apply Q.time.radauAdjointTest_global_norm_le_internal (k.val-2) u.val _ (fun i => (ψ i).val)
  · exact fun i => (ψ i).property.1
  · exact fun i => (oneDimRadauAdjoint_ordinaryPolynomial_unique_internal Q p k u i).choose_spec.1
  · exact fun i => Q.time.radauAdjointFamilyImage_ae_internal (k.val-2) (fun s => S (Q.spatial s)) (fun s => S (Q.reducedSpatial s)) ψ i

end SpaceTimeOptimality.Optimality
