module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimFinePathSpatialPriceInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimFinePathTimePriceInternal

/-! Every permitted collection of actual search outcomes has a path whose
price approaches the squared fine estimator from above as the budget grows. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- At price τ²/B, every minimizer scores at most η(F)²+ε once B is
large enough. A retained fine path witnesses that the minimum is finite.
The same budget threshold works for every marking tie and all model data. -/
theorem oneDimFinePath_eventually_affordable_internal (F : Mesh) (gStar : ℕ)
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
    (τ : NNReal) (ε : ℝ) (hε : 0<ε) :
    let N := fun z : C => OneDimUniformFloor.mesh domain roots gStar Cg Cr
      ⟨z.val.2-z.val.1,sub_pos.mpr (hC.node_left_lt_right_internal z.val z.property)⟩
    ∃ B₁ : ℕ, ∀ B≥B₁, ∀ (x : SpatialH10 n₁ Ω)
      (_ : x∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₁ Ω T P.time f)
      (out : (ℝ × ℝ) → Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal))),
      let u := oneDimRadauSolution domain roots T p k Cg Cr P hP F f x.value.val
      let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP F f x.value.val hf
      let β := τ^2/(B:NNReal)
      let e := oneDimPhysicalSearchWeightInternal F.val p k u f
      let start := oneDimPracticalInitialPriceInternal hC u.val.val f hf x
      let time := fun z => (oneDimPracticalTimeNodeInternal hC u.val.val f hf z).2
      let jump := oneDimPracticalInterfacePriceInternal hC u.val.val f hf
      let space := fun z => (out z).elim 0 fun q => oneDimFiniteSearchLeafSumInternal F.val z e q.1
      let cost := fun z => (out z).elim 0 fun q => q.1.cells.length
      let paths := TimePartition.retainedTilings (C.filter fun z => (out z).isSome) Cg
      let score := fun S : TimePartition T => S.tilingPrice start time space jump cost β
      (∀ z : C, (N z).PricedRunInternal (oneDimFiniteSearchWeightInternal F.val z.val e) β B (fun _ => 0) (out z.val)) →
      F.val.time∈paths ∧ (score F.val.time : ℝ)≤η^2+ε ∧
        ∀ S∈paths, (∀ A∈paths,score S≤score A) → (score S : ℝ)≤η^2+ε := by
  intro N
  have hgraded : F.val.time.IsForwardGraded Cg := by
    intro i j h
    unfold TimePartition.successor at h
    split at h
    next hi => cases h; exact F.property.2.1 i hi
    next => contradiction
  obtain ⟨B₀,hρ⟩ := oneDimFinePath_spatialPrice_le_internal F.val p k Cg Cr gStar hC hgraded
  let n := F.val.time.slabCount
  obtain ⟨m,hm⟩ := exists_nat_ge ((n:ℝ)*3*(τ:ℝ)^2*B₀/ε)
  refine ⟨max B₀ (m+1),?_⟩
  intro B hB x hx f hf out u η β e start time jump space cost paths score hrun
  have hc : B₀≤B := (le_max_left ..).trans hB
  have hmB : m+1≤B := (le_max_right ..).trans hB
  have hpos : 0<(B:ℝ) := by exact_mod_cast (show 0<B by omega)
  have hnum : (n:ℝ)*3*(τ:ℝ)^2*B₀/ε ≤ B := hm.trans (by exact_mod_cast (show m≤B by omega))
  have hcorr : (n:ℝ)*(3*((τ:ℝ)^2/B)*B₀) ≤ ε := by
    have hh := (div_le_iff₀ hε).mp hnum
    rw [show (n:ℝ)*(3*((τ:ℝ)^2/B)*B₀)=(n*3*(τ:ℝ)^2*B₀)/B by ring]
    exact (div_le_iff₀ hpos).mpr (hh.trans_eq (mul_comm ..))
  obtain ⟨hpath,hprice⟩ := hρ B hc u f hf x β out hrun
  have htime := oneDimFinePath_temporalPrice_le_estimator_internal P p k Cg Cr hP F hC x hx f hf β
  have hp : (score F.val.time : ℝ)≤η^2+ε := by
    apply (NNReal.coe_le_coe.mpr hprice).trans
    push_cast
    exact add_le_add htime hcorr
  exact ⟨hpath,hp,fun S _ hS => (NNReal.coe_le_coe.mpr (hS F.val.time hpath)).trans hp⟩

end SpaceTimeOptimality.Optimality
