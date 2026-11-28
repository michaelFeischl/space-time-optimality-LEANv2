module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimGraphBilinearSlabIntegralsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabShiftedAlternateMomentsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousGraphTrialInternal

/-! The actually selected interval solution, shifted by the common first
slab lift, satisfies the global conforming alternate-test heat equation. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
  (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q)
  (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "S" => oneDimConformingFESpaceSubmodule domain roots p
local notation "Ω" => domain.openDomain

/-- The global full-dual projected shifted load, with its exactly determined
physical polynomial representative on each of the actual mesh slabs. -/
theorem oneDimShiftedProjectedDualLoad_existsUnique_internal :
    letI : Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃! d : Lp (SpatialH10Dual n₁ Ω) 2 (volume.restrict (Ioo 0 T.val)), ∀ i,
      ⇑d =ᵐ[volume.restrict (Q.time.slab i)] fun t =>
        PolynomialModule.eval t (oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i) := by
  let : Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let D := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f
  let M (i : Fin Q.time.slabCount) := heatPolynomialModule_eval_memLp_Ioc_internal (D i) _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨d,hd,hunique⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T Q.time (fun i => (M i).toLp (fun t => PolynomialModule.eval t (D i)))
  exact ⟨d,fun i => (MemLp.toLp_eq_toLp_iff ..).mp (hd i),fun y hy => hunique y (fun i => (MemLp.toLp_eq_toLp_iff ..).mpr (hy i))⟩

/-- On every actual admissible comparison mesh the solution difference belongs
to the homogeneous graph trial and solves the single common heat form against
every member of the conforming alternate test space in global Bochner L². -/
theorem oneDimShiftedAlternateGalerkin_selected_internal
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
    (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P)
    (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    letI : Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let u := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
    let w := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ M.val M.property.1
    let d := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ M.val M.property.1 f).choose
    let W := oneDimHomogeneousGraphTrialInternal M.val p k
    let D := M.val.time.radauAdjointTestSpaceInternal (k.val-2) (fun i => S (M.val.spatial i)) (fun i => S (M.val.reducedSpatial i))
    ∃ x : W, x.val.fst.snd=u.val.val-w.val.val ∧ ∀ v : D,
      heatAmbientGraphBilinearInternal n₁ Ω T x.val v.val = heatTimeDualPairingInternal n₁ Ω T d v.val := by
  let : Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro u w d W D
  let Q := M.val
  let j := k.val-2
  obtain ⟨e,hval,_,he⟩ := oneDimFirstSlabShiftedCollocation_exists_internal P p k u₀ h₀ Cg Cr hP M f
  let x := heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q p k e)
  have hx : x∈W := (oneDimHomogeneousGraphTrial_mem_iff_internal Q p k x).mpr ⟨e,he.1,rfl⟩
  refine ⟨⟨x,hx⟩,(oneDimRadauTrialAmbientX_value_internal domain roots T Q p k e).trans hval,?_⟩
  intro v
  let A (i : Fin Q.time.slabCount) := (v.property i).choose
  let g (i : Fin Q.time.slabCount) := Q.time.radauAdjointLocalInternal i j (A i)
  have ha (i) := (v.property i).choose_spec
  have hg (i) : ⇑v.val =ᵐ[volume.restrict (Q.time.slab i)] g i := (ha i).2
  have hL := oneDimGraphBilinear_slab_integrals_internal Q p k e v.val g hg
  have hR := Q.time.sum_slab_dual_of_ae_internal n₁ Ω d v.val _ g
    (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ Q M.property.1 f).choose_spec.1 hg
  rw [hL,← hR,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hψ := (ha i).1
  exact oneDimShiftedAlternateMoments_on_slab_internal P p k u₀ h₀ Q M.property.1 f e he i (A i)
    (fun m hm => hψ.1 m (by have := k.property; omega))
    (fun t ht => (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mp (hψ.2.1 t ht))
    ((Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mp hψ.2.2)

end SpaceTimeOptimality.Optimality
