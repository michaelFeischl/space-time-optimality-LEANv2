module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimGraphTrialRepresentativeLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauGlobalStageUniquenessInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimZeroLoadPrismPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEStageDimensionInternal

/-! Finite stage coordinates for the homogeneous physical parabolic trial
space in its mesh-independent Hilbert product. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

local notation "Ω₁" => domain.openDomain
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "W₀" => oneDimHomogeneousGraphTrialInternal Q p k

/-- The actual nodes on the closed global time interval. -/
noncomputable def oneDimPhysicalStageTimeInternal (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
    Icc (0:ℝ) T.val :=
  ⟨_,oneDimSlab_mem_global_internal Q i ⟨_,Q.time.rightRadauNode_mem_slab i (k.val-2) l⟩⟩

/-- Evaluating the unique continuous V representative in every legal physical
stage slot is linear. -/
noncomputable def oneDimHomogeneousGraphStageLinearInternal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    W₀ →ₗ[ℝ] ((i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → ↥(oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l)) := by
  let : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let F := oneDimGraphTrialContinuousLinearInternal Q p k
  let t := oneDimPhysicalStageTimeInternal Q k
  have hmem (x : W₀) i l : F x (t i l) ∈ oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l := by
    let v := (oneDimGraphPoint_existsUnique_trial_internal Q p k x).choose
    have hv : F x=oneDimRadauTrialContinuousRepresentative domain roots T Q p k v :=
      oneDimGraphTrialContinuousLinear_apply_internal Q p k x
    rw [hv]
    let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k v
    by_cases h : l=Fin.last (k.val-2+1)
    · subst l
      rw [oneDimRadauLocalStageSpaceInternal,if_pos rfl]
      apply (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mpr
      obtain ⟨F₀,⟨ha,hr⟩,_⟩ := oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal domain roots T Q p k v
      rw [(oneDimRadauTrialContinuousRepresentative_iff domain roots T Q p k v F₀).mpr ha] at hr
      have he : t i (Fin.last (k.val-2+1)) = ⟨Q.time.cut i.succ, by
        constructor
        · rw [← Q.time.cut_zero]; exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
        · rw [← Q.time.cut_last]; exact Q.time.cut_strictMono.monotone (Fin.le_last _)⟩ :=
        Subtype.ext (Q.time.rightRadauNode_last i _)
      rw [he]
      exact hr i
    · rw [oneDimRadauLocalStageSpaceInternal,if_neg h]
      apply (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mpr
      have hP := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v i).choose_spec.1
      have ht := Q.time.rightRadauNode_mem_slab i (k.val-2) l
      exact (hP.2.2 _ ⟨ht.1.le,ht.2⟩ (t i l).property) ▸ hP.2.1 _ ht
  exact {
    toFun := fun x i l => ⟨F x (t i l),hmem x i l⟩
    map_add' := fun x y => funext fun i => funext fun l => Subtype.ext
      (congrArg (fun f => f (t i l)) (F.map_add x y))
    map_smul' := fun r x => funext fun i => funext fun l => Subtype.ext
      (congrArg (fun f => f (t i l)) (F.map_smul r x)) }

theorem oneDimHomogeneousGraphStageLinear_apply_internal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∀ (x : W₀) i l, (oneDimHomogeneousGraphStageLinearInternal Q p k x i l).val =
      oneDimRadauTrialContinuousRepresentative domain roots T Q p k
        (oneDimGraphPoint_existsUnique_trial_internal Q p k x).choose (oneDimPhysicalStageTimeInternal Q k i l) := by
  intro x i l
  rfl

/-- The coordinate map is bijective onto the complete stage product. -/
theorem oneDimHomogeneousGraphStageLinear_bijective_internal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    Function.Bijective (oneDimHomogeneousGraphStageLinearInternal Q p k) := by
  let : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let C := oneDimGraphPoint_existsUnique_trial_internal Q p k
  let L := oneDimHomogeneousGraphStageLinearInternal Q p k
  constructor
  · intro x y he
    have huv := oneDimRadauTrial_eq_of_global_stages_internal Q p k (C x).choose (C y).choose
      ((C x).choose_spec.1.1.trans (C y).choose_spec.1.1.symm) (fun i l _ =>
        (oneDimHomogeneousGraphStageLinear_apply_internal Q p k x i l).symm.trans
        ((congrArg (fun z : (∀ i l, ↥(oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l)) => (z i l).val) he).trans (oneDimHomogeneousGraphStageLinear_apply_internal Q p k y i l)))
    exact Subtype.ext ((C x).choose_spec.1.2.symm.trans (huv ▸ (C y).choose_spec.1.2))
  · intro s
    obtain ⟨v,hz,hv⟩ := oneDimRadauTrial_exists_of_global_stages_internal Q p k s
    let x : W₀ := ⟨_,(oneDimHomogeneousGraphTrial_mem_iff_internal Q p k _).mpr ⟨v,hz,rfl⟩⟩
    have hcv : v=(C x).choose := (C x).choose_spec.2 v ⟨hz,rfl⟩
    refine ⟨x,funext fun i => funext fun l => Subtype.ext ?_⟩
    rw [oneDimHomogeneousGraphStageLinear_apply_internal,← hcv]
    exact hv i l (oneDimPhysicalStageTimeInternal Q k i l).property

/-- The dimension of the actual homogeneous trial is the dimension of exactly
its legal Radau slots, including each reduced outgoing space. -/
theorem oneDimHomogeneousGraphTrial_finiteDimensional_internal :
    letI : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    FiniteDimensional ℝ W₀ ∧ Module.finrank ℝ W₀ = Module.finrank ℝ ((i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → ↥(oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l)) := by
  let : Fact (Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  letI (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
      FiniteDimensional ℝ (oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l) := by
    by_cases h : l = Fin.last (k.val-2+1)
    · have he : oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l = oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i) := if_pos h
      rw [he]
      exact oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
    · have he : oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l = oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i) := if_neg h
      rw [he]
      exact oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
  let e := LinearEquiv.ofBijective (oneDimHomogeneousGraphStageLinearInternal Q p k)
    (oneDimHomogeneousGraphStageLinear_bijective_internal Q p k)
  exact ⟨e.symm.finiteDimensional,e.finrank_eq⟩

end SpaceTimeOptimality.Optimality
