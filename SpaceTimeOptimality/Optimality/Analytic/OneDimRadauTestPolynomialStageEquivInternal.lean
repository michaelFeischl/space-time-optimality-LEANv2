module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousGraphStageEquivInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestSpaceBijectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceInternal

/-! The polynomial inputs for the alternate test on actual interval meshes
have the same legal stage coordinates as the homogeneous trial. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

local notation "S" => oneDimConformingFESpaceSubmodule domain roots p
local notation "V" => SpatialH10 (Subtype.mk 1 Nat.zero_lt_one) domain.openDomain

/-- The independent ordinary test polynomials used to build the alternate space. -/
abbrev OneDimRadauTestPolynomialFamilyInternal :=
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  (i : Fin Q.time.slabCount) → ↥(Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V) (k.val-2)
    (fun i => S (Q.spatial i)) (fun i => S (Q.reducedSpatial i)) i)

/-- All legal ordinary and reduced Radau values over the physical mesh. -/
abbrev OneDimRadauStageProductInternal :=
  (i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → ↥(oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l)

noncomputable def oneDimRadauTestPolynomialStageLinearInternal :
    OneDimRadauTestPolynomialFamilyInternal Q p k →ₗ[ℝ] OneDimRadauStageProductInternal Q p k := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let slot (x : OneDimRadauTestPolynomialFamilyInternal Q p k) (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :=
    PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) (x i).val
  have hslot x i l : slot x i l ∈ oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l := by
    by_cases h : l=Fin.last (k.val-2+1)
    · subst l
      simp only [slot,Q.time.rightRadauNode_last,oneDimRadauLocalStageSpaceInternal, ↓reduceIte]
      exact (x i).property.2.2
    · rw [oneDimRadauLocalStageSpaceInternal,if_neg h]
      exact (x i).property.2.1 _ (Q.time.rightRadauNode_mem_slab i (k.val-2) l)
  exact {
    toFun := fun x i l => ⟨slot x i l,hslot x i l⟩
    map_add' := fun x y => funext fun i => funext fun l => Subtype.ext ((PolynomialModule.eval _).map_add (x i).val (y i).val)
    map_smul' := fun r x => funext fun i => funext fun l => Subtype.ext ((PolynomialModule.eval _).map_smul r (x i).val) }

/-- Evaluation of the polynomial inputs gives all legal stages exactly once.
The inverse uses the already proved image of the actual continuous trial. -/
theorem oneDimRadauTestPolynomialStage_bijective_internal :
    Function.Bijective (oneDimRadauTestPolynomialStageLinearInternal Q p k) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let j := k.val-2
  constructor
  · intro x y he
    funext i
    apply Subtype.ext
    apply heatPolynomialModule_eq_of_fin_nodes_internal (Q.time.rightRadauNode i j) (Q.time.rightRadauNode_injective i j)
    · intro m hm; exact (x i).property.1 m (by omega)
    · intro m hm; exact (y i).property.1 m (by omega)
    · intro l
      exact congrArg (fun s : OneDimRadauStageProductInternal Q p k => (s i l).val) he
  · intro s
    obtain ⟨u,_,hs⟩ := oneDimRadauTrial_exists_of_global_stages_internal Q p k s
    obtain ⟨d,hd⟩ := oneDimTrialRadauImage_mem_test_internal Q p k u
    have h := (oneDimTrialRadauImage_eq_iff_stages_internal Q p k u d).mp hd.symm
    let P (i : Fin Q.time.slabCount) := (d.property i).choose
    have hP (i) : P i ∈ Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V) j
        (fun l => S (Q.spatial l)) (fun l => S (Q.reducedSpatial l)) i := by
      have hi := (d.property i).choose_spec
      refine ⟨fun m hm => hi.1 m (by dsimp [j] at hm; omega),fun t ht => ?_,?_⟩
      · exact (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mpr (hi.2.1 t ht)
      · exact (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mpr hi.2.2.2
    refine ⟨fun i => ⟨P i,hP i⟩,funext fun i => funext fun l => Subtype.ext ?_⟩
    have ht := (oneDimPhysicalStageTimeInternal Q k i l).property
    exact (h i l ht).symm.trans (hs i l ht)

/-- The true homogeneous graph space and the independent ordinary test
polynomials are linearly equivalent on the whole, possibly varying mesh. -/
noncomputable def oneDimGraphTrialTestPolynomialEquivInternal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    (oneDimHomogeneousGraphTrialInternal Q p k) ≃ₗ[ℝ] OneDimRadauTestPolynomialFamilyInternal Q p k := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  exact (LinearEquiv.ofBijective _ (oneDimHomogeneousGraphStageLinear_bijective_internal Q p k)).trans
    (LinearEquiv.ofBijective _ (oneDimRadauTestPolynomialStage_bijective_internal Q p k)).symm

end SpaceTimeOptimality.Optimality
