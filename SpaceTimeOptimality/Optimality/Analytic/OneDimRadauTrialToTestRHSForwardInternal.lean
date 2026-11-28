module
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointFEMeetInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTestRHS
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPiecewiseInterpolationCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabInterpolationCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauFEPolynomialCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

/-! A continuous Radau trial restricts to actual slabs, and its piecewise interpolation lies in the test RHS. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Restrict a closed-interval continuous function to one actual half-open slab. -/
@[expose] def TimePartition.continuousSlabRestrict
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (i : Fin P.slabCount) (E : Type*) [TopologicalSpace E]
    (f : ContinuousMap (Icc (0 : ℝ) tEnd.val) E) :
    ContinuousMap (P.slab i) E := by
  have hsubset : P.slab i ⊆ Icc (0 : ℝ) tEnd.val := by
    intro t ht
    have hzero : (0 : ℝ) ≤ P.cut i.castSucc := by
      rw [← P.cut_zero]
      exact P.cut_strictMono.monotone (Fin.zero_le _)
    have hlast : P.cut i.succ ≤ tEnd.val := by
      rw [← P.cut_last]
      exact P.cut_strictMono.monotone (Fin.le_last _)
    exact ⟨le_trans hzero ht.1.le, le_trans ht.2 hlast⟩
  exact f.comp ⟨fun t => ⟨t.val, hsubset t.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Restrict the unique continuous trial representative with its proved endpoint FE property. -/
@[expose] noncomputable def oneDimRadauTrialSlabFamily_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
      ∀ i : Fin Q.time.slabCount, ContinuousMap (Q.time.slab i)
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let f := (oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal
    domain rootCount tEnd Q p k u).choose
  exact fun i => Q.time.continuousSlabRestrict i _ f

/-- The piecewise Radau interpolation of any continuous one-dimensional trial class lies in the displayed neutral test RHS. -/
theorem oneDimRadauTrial_piecewiseInterpolation_mem_testRHS_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
      ∃ w : OneDimRadauTestRHS domain rootCount tEnd Q p k,
        w.val = (Q.time.rightRadauPiecewiseInterpolation
          (k.val - 2)
          (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
          (oneDimRadauTrialSlabFamily_internal domain rootCount tEnd Q p k u)).val) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let V := SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
  let j := k.val - 2
  let fam := oneDimRadauTrialSlabFamily_internal domain rootCount tEnd Q p k u
  let g := Q.time.rightRadauPiecewiseInterpolation j V fam
  let hrep := oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal
    domain rootCount tEnd Q p k u
  let f := hrep.choose
  have hf := hrep.choose_spec.left
  have hcutGlobal (c : Fin (Q.time.slabCount + 1)) :
      Q.time.cut c ∈ Icc (0 : ℝ) tEnd.val := by
    constructor
    · rw [← Q.time.cut_zero]
      exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
    · rw [← Q.time.cut_last]
      exact Q.time.cut_strictMono.monotone (Fin.le_last _)
  refine ⟨⟨g.val, ?_⟩, ?_⟩
  · intro i
    obtain ⟨P, hPdeg, hPFE, hPeq, hPleft⟩ :=
      oneDimRadauTrial_slabTrace_internal
        domain rootCount tEnd Q p k u i f hf.1
    let R := Q.time.rightRadauInterpolation i j V (fam i)
    obtain ⟨q, hq⟩ := R.property
    have hslabGlobal (t : ℝ) (ht : t ∈ Q.time.slab i) :
        t ∈ Icc (0 : ℝ) tEnd.val :=
      ⟨le_trans (hcutGlobal i.castSucc).1 ht.1.le,
        le_trans ht.2 (hcutGlobal i.succ).2⟩
    have hfam (t : ℝ) (ht : t ∈ Q.time.slab i) :
        fam i ⟨t, ht⟩ = f ⟨t, hslabGlobal t ht⟩ := by
      change (Q.time.continuousSlabRestrict i V f) ⟨t, ht⟩ = _
      rfl
    have hRnodes (a : Fin (j + 2)) :
        R.val ⟨Q.time.rightRadauNode i j a,
          Q.time.rightRadauNode_mem_slab i j a⟩ =
        fam i ⟨Q.time.rightRadauNode i j a,
          Q.time.rightRadauNode_mem_slab i j a⟩ :=
      (Q.time.rightRadauInterpolation_iff i j V (fam i) R).mp rfl a
    let S := oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)
    have hSSet : (S : Set V) =
        oneDimConformingFESpace domain rootCount p (Q.spatial i) :=
      oneDimConformingFESpaceSubmodule_coe domain rootCount p (Q.spatial i)
    have hnodeFE (a : Fin (j + 2)) :
        PolynomialModule.eval (Q.time.rightRadauNode i j a) q.val ∈ S := by
      let t := Q.time.rightRadauNode i j a
      have ht : t ∈ Q.time.slab i := Q.time.rightRadauNode_mem_slab i j a
      have hqe : PolynomialModule.eval t q.val = fam i ⟨t, ht⟩ := by
        exact (hq ⟨t, ht⟩).symm.trans (hRnodes a)
      have htrace : f ⟨t, hslabGlobal t ht⟩ = PolynomialModule.eval t P :=
        hPeq t ⟨ht.1.le, ht.2⟩ (hslabGlobal t ht)
      change PolynomialModule.eval t q.val ∈ (S : Set V)
      rw [hSSet, hqe, hfam t ht, htrace]
      exact hPFE t ht
    have hcoeff : ∀ m : ℕ, q.val.coeff m ∈ S :=
      heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal
        S (Q.time.rightRadauNode i j) q.val
        (Q.time.rightRadauNode_injective i j)
        (by intro m hm; exact q.property m (by omega)) hnodeFE
    refine ⟨q.val, ?_, ?_, ?_, ?_⟩
    · intro m hm
      exact q.property m (by dsimp [j]; omega)
    · intro t ht
      have hvalS := heatPolynomialModule_eval_mem_submodule_internal S q.val hcoeff t
      change PolynomialModule.eval t q.val ∈ (S : Set V) at hvalS
      rwa [hSSet] at hvalS
    · have hg := (Q.time.rightRadauPiecewiseInterpolation_iff j V fam g).mp rfl
      have hgae : (g.val : ℝ → V) =ᵐ[volume.restrict (Q.time.slab i)]
          (fun t : ℝ => PolynomialModule.eval t q.val) := by
        filter_upwards [hg i, ae_restrict_mem (by simp [TimePartition.slab])] with
          t hgt ht
        exact (hgt ht).trans (hq ⟨t, ht⟩)
      have hle : volume.restrict (Q.time.slab i) ≤
          volume.restrict (Ioo 0 tEnd.val) := by
        rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd Q.time i]
        exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i
      have hglobal : MemLp (g.val : ℝ → V) 2
          (volume.restrict (Q.time.slab i)) :=
        (Lp.memLp g.val).mono_measure hle
      have hpolyMem : MemLp (fun t : ℝ => PolynomialModule.eval t q.val) 2
          (volume.restrict (Q.time.slab i)) :=
        heatPolynomialModule_eval_memLp_Ioc_internal q.val
          (Q.time.cut i.castSucc) (Q.time.cut i.succ)
          (Q.time.cut_strictMono i.castSucc_lt_succ)
      change hglobal.toLp (g.val : ℝ → V) =
        hpolyMem.toLp (fun t : ℝ => PolynomialModule.eval t q.val)
      exact (MemLp.toLp_eq_toLp_iff hglobal hpolyMem).mpr hgae
    · let a : Fin (j + 2) := Fin.last (j + 1)
      have ht : Q.time.rightRadauNode i j a ∈ Q.time.slab i :=
        Q.time.rightRadauNode_mem_slab i j a
      have hqe : PolynomialModule.eval (Q.time.rightRadauNode i j a) q.val =
          fam i ⟨Q.time.rightRadauNode i j a, ht⟩ :=
        (hq ⟨Q.time.rightRadauNode i j a, ht⟩).symm.trans (hRnodes a)
      have hright : PolynomialModule.eval (Q.time.rightRadauNode i j a) q.val ∈
          oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
        rw [hqe, hfam _ ht]
        simpa only [a, Q.time.rightRadauNode_last] using hf.2 i
      simpa only [a, Q.time.rightRadauNode_last] using hright
  · rfl

end SpaceTimeOptimality.Optimality
