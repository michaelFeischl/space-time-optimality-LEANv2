module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphCoordinateLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialScalarInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAmbientXInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialNestingInternal

/-! Homogeneous conforming interval trials in the common Hilbert graph
product. Refinement preserves these exact subspaces, including the H trace. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω₁" => domain.openDomain
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k

/-- All the actual trial values in the mesh-independent weak-time graph. -/
noncomputable def oneDimWeakTrialSubmoduleInternal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    Submodule ℝ (HeatWeakTimeGraphInternal n₁ Ω₁ T) := by
  letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  exact {
    carrier := {x | ∃ v : Trial, v.val.val=x.val}
    zero_mem' := oneDimRadauTrial_zero_internal Q p k
    smul_mem' := by
      rintro r x ⟨v,hv⟩
      obtain ⟨w,hw⟩ := oneDimRadauTrial_smul_internal Q p k r v
      exact ⟨w,hw.trans (congrArg (r•·) hv)⟩
    add_mem' := by
      rintro x y ⟨v,hv⟩ ⟨w,hw⟩
      obtain ⟨t,ht⟩ := oneDimRadauTrial_smul_internal Q p k (-1) w
      obtain ⟨e,he,_,_⟩ := oneDimRadauTrial_difference_internal Q p k v t
      refine ⟨e,?_⟩
      rw [he,ht,neg_one_smul,sub_neg_eq_add,hv,hw]
      rfl }

/-- The exact homogeneous trial space embedded in the common product, with
zero initial trace imposed by the kernel of the actual linear trace. -/
noncomputable def oneDimHomogeneousGraphTrialInternal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    Submodule ℝ (HeatAmbientGraphCoordinatesInternal n₁ Ω₁ T) := by
  letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  exact ((oneDimWeakTrialSubmoduleInternal Q p k) ⊓ (heatWeakTimeGraphTraceZeroLinearInternal n₁ Ω₁ T).ker).map
    (heatWeakGraphCoordinateLinearInternal n₁ Ω₁ T)

/-- These homogeneous subspaces of a single Hilbert product are nested on
every reachable refinement, including changes of the outgoing spatial space. -/
theorem oneDimHomogeneousGraphTrial_mono_internal
    (U : OneDimSpaceTimeMesh domain roots T) (href : Q.Reachable k U) :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimHomogeneousGraphTrialInternal Q p k ≤ oneDimHomogeneousGraphTrialInternal U p k := by
  letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  apply Submodule.map_mono
  apply inf_le_inf_right
  rintro g ⟨v,hv⟩
  obtain ⟨w,hw,_⟩ := oneDimRadauTrial_existsUnique_on_refinement_internal p k href v
  exact ⟨w,hw.trans hv⟩

theorem oneDimRadauTrial_graphTrace_eq_initial_internal (v : Trial) :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k v
    heatWeakTimeGraphTraceZeroLinearInternal n₁ Ω₁ T (heatAmbientAsWeakGraphInternal n₁ Ω₁ T x) =
      oneDimRadauTrialInitialHTrace domain roots T Q p k v := by
  letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro x
  let g := heatAmbientAsWeakGraphInternal n₁ Ω₁ T x
  let V := spatialH10ValueContinuousInternal n₁ Ω₁
  let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k v
  let H : C(Icc (0:ℝ) T.val,SpatialL2 n₁ Ω₁) := ⟨fun t => V (f t),V.continuous.comp f.continuous⟩
  have hx := oneDimRadauTrialAmbientX_value_internal domain roots T Q p k v
  have hv := (oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k v f).mp rfl
  have he : H=(heatWeakTimeGraph_HTrace_existsUnique_internal n₁ Ω₁ T g).choose := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n₁ Ω₁ T g).choose_spec.2
    filter_upwards [hv,heatWeakTimeGraphValueHInternal_ae n₁ Ω₁ T g] with t ht hH
    intro hm
    change V (f ⟨t,_⟩)=(heatWeakTimeGraphValueHInternal n₁ Ω₁ T g) t
    rw [ht,hH]
    exact congrArg (fun z : HeatTimeL2V n₁ Ω₁ T => V ((show Lp (SpatialH10 n₁ Ω₁) 2
      (volume.restrict (Ioo 0 T.val)) from z) t)) hx.symm
  exact congrArg (fun f : C(Icc (0:ℝ) T.val,SpatialL2 n₁ Ω₁) => f ⟨0,le_rfl,T.property.le⟩) he.symm

/-- A product vector belongs precisely when it is the coordinate image of
a genuine conforming trial with the original zero H trace. -/
theorem oneDimHomogeneousGraphTrial_mem_iff_internal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∀ x, x ∈ oneDimHomogeneousGraphTrialInternal Q p k ↔
      ∃ v : Trial, oneDimRadauTrialInitialHTrace domain roots T Q p k v=0 ∧
        heatAmbientGraphPointInternal n₁ Ω₁ T (oneDimRadauTrialAmbientX_internal domain roots T Q p k v)=x := by
  letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro x
  let A := oneDimRadauTrialAmbientX_internal domain roots T Q p k
  let g := heatAmbientAsWeakGraphInternal n₁ Ω₁ T
  have hv (v : Trial) : (g (A v)).val=v.val.val := oneDimRadauTrialAmbientX_value_internal domain roots T Q p k v
  constructor
  · rintro ⟨z,⟨⟨v,hv'⟩,hz⟩,rfl⟩
    have hzg : z=g (A v) := Subtype.ext (hv'.symm.trans (hv v).symm)
    subst z
    exact ⟨v,(oneDimRadauTrial_graphTrace_eq_initial_internal Q p k v).symm.trans hz,
      (heatWeakGraphCoordinateLinear_asWeak_internal n₁ Ω₁ T (A v)).symm⟩
  · rintro ⟨v,ht,rfl⟩
    exact ⟨g (A v),⟨⟨v,(hv v).symm⟩,(oneDimRadauTrial_graphTrace_eq_initial_internal Q p k v).trans ht⟩,
      heatWeakGraphCoordinateLinear_asWeak_internal n₁ Ω₁ T (A v)⟩

end SpaceTimeOptimality.Optimality
