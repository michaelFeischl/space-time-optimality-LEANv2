module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimPhysicalComparisonPathInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimFinePathTimePriceInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimFineComparisonForestsInternal

/-! A budget linear in the number of prisms of the fine mesh suffices
for the score test when its estimator is sufficiently reduced. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})

/-- Quantitative fine-path price comparison at fixed β. Both constants
precede all data, spatial roots, time levels, active meshes and ties.
The minimum over retained paths obeys the same upper bound. -/
theorem oneDimFinePath_price_le_linear_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ, ∀ (domain : SpatialInterval) (roots : {m : ℕ // 0<m}) (T : {t : ℝ // 0<t})
      (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (Cr : {c : ℝ // 0<c})
      (P : OneDimSpaceTimeMesh domain roots T) (hP : P.IsAdmissible Cg Cr)
      (F : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P) (C : Finset (ℝ × ℝ))
      (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
      (x : SpatialH10 n₁ domain.openDomain) (_ : x∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (β : NNReal) (_ : 0<β) (B : ℕ)
      (out : (ℝ × ℝ) → Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal))),
      letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      let u := oneDimRadauSolution domain roots T p k Cg Cr P hP F f x.value.val
      let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP F f x.value.val hf
      let e := oneDimPhysicalSearchWeightInternal F.val p k u f
      let N := fun z : C => OneDimUniformFloor.mesh domain roots gStar Cg Cr
        ⟨z.val.2-z.val.1,sub_pos.mpr (hC.node_left_lt_right_internal z.val z.property)⟩
      let start := oneDimPracticalInitialPriceInternal hC u.val.val f hf x
      let time := fun z => (oneDimPracticalTimeNodeInternal hC u.val.val f hf z).2
      let jump := oneDimPracticalInterfacePriceInternal hC u.val.val f hf
      let space := fun z => (out z).elim 0 fun q => oneDimFiniteSearchLeafSumInternal F.val z e q.1
      let cost := fun z => (out z).elim 0 fun q => q.1.cells.length
      let paths := TimePartition.retainedTilings (C.filter fun z => (out z).isSome) Cg
      let score := fun A : TimePartition T => A.tilingPrice start time space jump cost β
      (∀ z : C, (N z).PricedRunInternal (oneDimFiniteSearchWeightInternal F.val z.val e) β B (fun _ => 0) (out z.val)) →
      η^2+(β:ℝ)*(K*F.val.prismCount:ℕ)≤(β:ℝ)*B →
      F.val.time∈paths ∧ (score F.val.time : ℝ)≤3*(η^2+(β:ℝ)*(K*F.val.prismCount:ℕ)) ∧
        ∀ A∈paths,(∀ Q∈paths,score A≤score Q) → (score A : ℝ)≤3*(η^2+(β:ℝ)*(K*F.val.prismCount:ℕ)) := by
  obtain ⟨K,hK⟩ := oneDimFinePath_zeroErrorForests_internal gStar Cg
  refine ⟨K,?_⟩
  intro domain roots T p k Cr P hP F C hC x hx f hf β hβ B out
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro u η e N start time jump space cost paths score hr hbudget
  obtain ⟨S,hS,hzero,hcount⟩ := hK domain roots T Cr F.val F.property.2
  let Q := F.val.time
  let z := fun i : Fin Q.slabCount => (Q.cut i.castSucc,Q.cut i.succ)
  have hgraded : Q.IsForwardGraded Cg := by
    intro i j h
    unfold TimePartition.successor at h
    split at h
    next hi => cases h; exact F.property.2.1 i hi
    next => contradiction
  have hq : Q∈TimePartition.retainedTilings C Cg :=
    ⟨hgraded,fun i => hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let temp := Q.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β
  let E := fun i => oneDimFiniteSearchLeafSumInternal F.val (z i) e (S i)+β*(S i).cells.length
  have htime := oneDimFinePath_temporalPrice_le_estimator_internal P p k Cg Cr hP F hC x hx f hf β
  have hcount' : (∑ i, E i)≤β*(↑(K*F.val.prismCount):NNReal) := by
    calc
      _ = β*(↑(∑ i,(S i).cells.length):NNReal) := by
        simp only [Nat.cast_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact (congrArg (fun x : NNReal => x+β*(S i).cells.length) (hzero e i)).trans (zero_add _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) zero_le
  have hL : ((temp+∑ i,E i:NNReal):ℝ)≤η^2+(β:ℝ)*(K*F.val.prismCount:ℕ) := by
    exact add_le_add htime (by exact_mod_cast hcount')
  have hcap : temp+∑ i,E i≤β*B := by exact_mod_cast hL.trans hbudget
  obtain ⟨hpath,hscore⟩ := oneDimPhysicalPricedSearch_comparatorPath_internal F.val p k Cg Cr gStar hC u f hf x β hβ B out Q hq S hr
    (fun i => ⟨(hS i).1,(hS i).2.2⟩) hcap
  have hactual : (score Q:ℝ)≤3*(η^2+(β:ℝ)*(K*F.val.prismCount:ℕ)) :=
    (show (score Q:ℝ)≤3*((temp+∑ i,E i:NNReal):ℝ) by exact_mod_cast hscore).trans (mul_le_mul_of_nonneg_left hL (by norm_num))
  exact ⟨hpath,hactual,fun A _ hmin => (NNReal.coe_le_coe.mpr (hmin Q hpath)).trans hactual⟩

end SpaceTimeOptimality.Optimality
