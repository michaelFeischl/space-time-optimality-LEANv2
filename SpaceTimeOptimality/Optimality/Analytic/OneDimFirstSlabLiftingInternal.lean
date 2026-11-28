module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialNestingInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule

/-! The common affine lifting of the resolved datum on the first initial time slab. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))

/-- The positive right cut of the first original time slab. -/
def TimePartition.firstSlabRightCutInternal (A : TimePartition T) : ℝ :=
  A.cut (⟨0,A.slabCount_pos⟩ : Fin A.slabCount).succ

theorem TimePartition.firstSlabRightCutInternal_pos (A : TimePartition T) : 0 < A.firstSlabRightCutInternal := by
  rw [← A.cut_zero]
  exact A.cut_strictMono (show (0 : Fin (A.slabCount+1)) < (⟨0,A.slabCount_pos⟩ : Fin A.slabCount).succ by
    exact Nat.zero_lt_one)

include h₀

/-- The common first-slab ramp is realized by an actual global trial with its
specified continuous representative at every physical time. -/
theorem oneDimFirstSlabLifting_existsUnique_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃! w : OneDimRadauTrialGlobalLpIntersection domain roots T P p k,
      ∀ t : Icc (0:ℝ) T.val, oneDimRadauTrialContinuousRepresentative domain roots T P p k w t =
        max (1-t.val/P.time.firstSlabRightCutInternal) 0 • u₀ := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let V := SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let j : Fin P.time.slabCount := ⟨0,P.time.slabCount_pos⟩
  let b := P.time.firstSlabRightCutInternal
  have hb : 0 < b := P.time.firstSlabRightCutInternal_pos
  let W := PolynomialModule.single ℝ 0 u₀ - PolynomialModule.single ℝ 1 (b⁻¹ • u₀)
  have hW (s : ℝ) : PolynomialModule.eval s W = (1-s/b) • u₀ := by
    simp only [W,map_sub,PolynomialModule.eval_single,pow_zero,pow_one,one_smul,smul_smul,
      sub_smul,div_eq_mul_inv]
  let A (i : Fin P.time.slabCount) : PolynomialModule ℝ V := if i=j then W else 0
  let f : C(Icc (0:ℝ) T.val,V) := ⟨fun t => max (1-t.val/b) 0 • u₀,
    ((continuous_const.sub (continuous_subtype_val.div_const b)).max continuous_const).smul continuous_const⟩
  have hdeg (i : Fin P.time.slabCount) (n : ℕ) (hn : k.val < n) : (A i).coeff n = 0 := by
    have hk := k.property
    by_cases hij : i=j
    · change (if i=j then W else 0).coeff n = 0
      rw [ite_eq_left hij]
      change (PolynomialModule.single ℝ 0 u₀).coeff n - (PolynomialModule.single ℝ 1 (b⁻¹ • u₀)).coeff n = 0
      simp only [PolynomialModule.coeff_single,Finsupp.single_eq_of_ne (show n ≠ (0:ℕ) by omega),
        Finsupp.single_eq_of_ne (show n ≠ (1:ℕ) by omega),sub_zero]
    · simp [A,hij]
  have hFE (i : Fin P.time.slabCount) (s : ℝ) (_hs : s ∈ P.time.slab i) :
      PolynomialModule.eval s (A i) ∈ oneDimConformingFESpace domain roots p (P.spatial i) := by
    rw [← oneDimConformingFESpaceSubmodule_coe]
    change PolynomialModule.eval s (A i) ∈ oneDimConformingFESpaceSubmodule domain roots p (P.spatial i)
    by_cases hi : i=j
    · subst i
      rw [show A j=W by simp [A],hW]
      apply Submodule.smul_mem
      rw [← SetLike.mem_coe,oneDimConformingFESpaceSubmodule_coe]
      exact h₀
    · rw [show A i=0 by simp [A,hi],map_zero]
      exact Submodule.zero_mem _
  have hagree (i : Fin P.time.slabCount) (s : ℝ) (hs : s ∈ P.time.slab i) (ht : s ∈ Icc (0:ℝ) T.val) :
      f ⟨s,ht⟩ = PolynomialModule.eval s (A i) := by
    change max (1-s/b) 0 • u₀ = _
    by_cases hi : i=j
    · subst i
      rw [show A j=W by simp [A],hW,max_eq_left]
      exact sub_nonneg.mpr ((div_le_one hb).mpr hs.2)
    · have hig : 0 < i.val := Nat.pos_of_ne_zero (fun hz => hi (Fin.ext hz))
      have hij : j.succ ≤ i.castSucc := hig
      have hbs : b ≤ s := ((P.time.cut_strictMono.monotone hij).trans hs.1.le)
      rw [show A i=0 by simp [A,hi],map_zero,max_eq_right (sub_nonpos.mpr ((one_le_div hb).mpr hbs)),zero_smul]
  obtain ⟨w,hw⟩ := oneDimRadauTrial_exists_of_continuous_slab_polynomials domain roots T P p k f A hdeg hFE hagree
  refine ⟨w,fun t => DFunLike.congr_fun hw t,?_⟩
  intro w' hw'
  apply Subtype.ext
  apply Subtype.ext
  apply Lp.ext
  have hf := (oneDimRadauTrialContinuousRepresentative_iff domain roots T P p k w f).mp hw.symm
  have hf' := (oneDimRadauTrialContinuousRepresentative_iff domain roots T P p k w' f).mp
    (ContinuousMap.ext (fun t => (hw' t).symm))
  filter_upwards [hf,hf',ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := T.val))]
    with t h h' ht
  exact (h' (Ioo_subset_Icc_self ht)).symm.trans (h (Ioo_subset_Icc_self ht))

/-- The actual first-mesh trial representing the common initial data lifting. -/
noncomputable def oneDimFirstSlabLiftingInternal :
    OneDimRadauTrialGlobalLpIntersection domain roots T P p k :=
  (oneDimFirstSlabLifting_existsUnique_internal P p k u₀ h₀).choose

/-- Retagging the one fixed global trial class on any reachable mesh preserves the
ramp everywhere, the initial datum, and the zero trace at every original right cut. -/
theorem oneDimFirstSlabLifting_on_refinement_internal
    (Q : OneDimSpaceTimeMesh domain roots T) (href : P.Reachable k Q) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let w := oneDimFirstSlabLiftingInternal P p k u₀ h₀
    ∃! v : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k,
      v.val.val = w.val.val ∧
        let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k v
        (∀ t : Icc (0:ℝ) T.val, f t = max (1-t.val/P.time.firstSlabRightCutInternal) 0 • u₀) ∧
        f ⟨0,le_rfl,T.property.le⟩ = u₀ ∧
        ∀ t : Icc (0:ℝ) T.val, P.time.firstSlabRightCutInternal ≤ t.val → f t = 0 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro w
  let hs := oneDimRadauTrial_existsUnique_on_refinement_internal p k href w
  let v := hs.choose
  have he : v.val.val = w.val.val := hs.choose_spec.1
  have hrep := oneDimRadauTrialContinuousRepresentative_eq_on_refinement_internal p k w v he
  have hw := (oneDimFirstSlabLifting_existsUnique_internal P p k u₀ h₀).choose_spec.1
  let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k v
  have hval (t : Icc (0:ℝ) T.val) : f t = max (1-t.val/P.time.firstSlabRightCutInternal) 0 • u₀ :=
    (DFunLike.congr_fun hrep t).trans (hw t)
  refine ⟨v,⟨he,hval,?_,?_⟩,fun v' hv' => hs.choose_spec.2 v' hv'.1⟩
  · simpa only [zero_div,sub_zero,max_eq_left zero_le_one,one_smul] using hval ⟨0,le_rfl,T.property.le⟩
  · intro t ht
    rw [hval,max_eq_right (sub_nonpos.mpr ((one_le_div P.time.firstSlabRightCutInternal_pos).mpr ht)),zero_smul]

/-- The actual outgoing value on every refined slab is the ramp evaluated at its
own cut; the outgoing value on each original slab is zero. -/
theorem oneDimFirstSlabLifting_rightCuts_internal
    (Q : OneDimSpaceTimeMesh domain roots T) (href : P.Reachable k Q) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let v := (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ Q href).choose
    let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k v
    (∀ i : Fin Q.time.slabCount, ∀ ht : Q.time.cut i.succ ∈ Icc (0:ℝ) T.val,
      f ⟨Q.time.cut i.succ,ht⟩ = max (1-Q.time.cut i.succ/P.time.firstSlabRightCutInternal) 0 • u₀) ∧
    ∀ i : Fin P.time.slabCount, ∀ ht : P.time.cut i.succ ∈ Icc (0:ℝ) T.val,
      f ⟨P.time.cut i.succ,ht⟩ = 0 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro v f
  have hs := (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ Q href).choose_spec.1.2
  refine ⟨fun i ht => hs.1 ⟨_,ht⟩,?_⟩
  intro i ht
  apply hs.2.2 ⟨_,ht⟩
  apply P.time.cut_strictMono.monotone
  exact Nat.succ_le_succ (Nat.zero_le i.val)

end SpaceTimeOptimality.Optimality
