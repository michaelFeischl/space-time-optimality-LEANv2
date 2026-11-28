module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimFinePathLinearBudgetInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelBudgetSearchInternal

/-! At a budget linear in the fine mesh size, all minimizing ties pass
the actual score test and yield admissible meshes to submit to the solver. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})

/-- Once the fine estimator is at most one quarter of the threshold and
the budget covers sixteen times the linear cost, every permitted choice
of spatial searches has a minimizer. Every minimizing time path produces
an admissible neighbor overlay with at most three budgets of prisms. -/
theorem oneDimFinePath_linearBudgetCandidate_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ, ∀ (domain : SpatialInterval) (roots : {m : ℕ // 0<m}) (T : {t : ℝ // 0<t})
      (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (Cr : {c : ℝ // 0<c})
      (P : OneDimSpaceTimeMesh domain roots T) (hP : P.IsAdmissible Cg Cr)
      (_ : ∀ i, (P.spatial i).Refines (oneDimUniformGenerationMesh domain roots gStar))
      (F : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P) (C : Finset (ℝ × ℝ))
      (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
      (x : SpatialH10 n₁ domain.openDomain) (_ : x∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₁ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
      (τ : NNReal) (_ : 0<τ) (B : ℕ) (_ : 0<B) (_ : 16*(K*F.val.prismCount)≤B),
      letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      let u := oneDimRadauSolution domain roots T p k Cg Cr P hP F f x.value.val
      let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP F f x.value.val hf
      let β := τ^2/(B:NNReal)
      let e := oneDimPhysicalSearchWeightInternal F.val p k u f
      let N := fun z : C => OneDimUniformFloor.mesh domain roots gStar Cg Cr
        ⟨z.val.2-z.val.1,sub_pos.mpr (hC.node_left_lt_right_internal z.val z.property)⟩
      let valid := fun (out : (ℝ × ℝ) → Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal))) =>
        ∀ z : C, (N z).PricedRunInternal (oneDimFiniteSearchWeightInternal F.val z.val e) β B (fun _ => 0) (out z.val)
      η ≤ (τ:ℝ)/4 → (∃ out, valid out) ∧ ∀ out, valid out →
      let start := oneDimPracticalInitialPriceInternal hC u.val.val f hf x
      let time := fun z => (oneDimPracticalTimeNodeInternal hC u.val.val f hf z).2
      let jump := oneDimPracticalInterfacePriceInternal hC u.val.val f hf
      let space := fun z => (out z).elim 0 fun q => oneDimFiniteSearchLeafSumInternal F.val z e q.1
      let cost := fun z => (out z).elim 0 fun q => q.1.cells.length
      let paths := TimePartition.retainedTilings (C.filter fun z => (out z).isSome) Cg
      let score := fun A : TimePartition T => A.tilingPrice start time space jump cost β
      (∃ A∈paths, ∀ Q∈paths, score A≤score Q) ∧
        ∀ A∈paths, (∀ Q∈paths, score A≤score Q) → score A≤τ^2 ∧
          ∃ (M : OneDimSpaceTimeMesh domain roots T) (U : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P),
            M.time=A ∧ (∀ i, ∃ marks, out (M.time.cut i.castSucc,M.time.cut i.succ)=some (M.spatial i,marks)) ∧
            U.val=M.neighborOverlayInternal ∧ U.val.prismCount≤3*B := by
  obtain ⟨K,hK⟩ := oneDimFinePath_price_le_linear_internal gStar Cg
  refine ⟨K,?_⟩
  intro domain roots T p k Cr P hP hbase F C hC x hx f hf τ hτ B hB hcount
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro u η β e N valid hη
  have hB' : 0<(B:ℝ) := by exact_mod_cast hB
  have hβ : 0<β := div_pos (pow_pos hτ _) (by exact_mod_cast hB)
  have hscale : (β:ℝ)*(B:ℝ)=(τ:ℝ)^2 := by
    change ((τ:ℝ)^2/B)*B=_
    exact div_mul_cancel₀ _ hB'.ne'
  have hscaled := mul_le_mul_of_nonneg_left
    (show 16*(↑(K*F.val.prismCount):ℝ)≤B by exact_mod_cast hcount) (NNReal.coe_nonneg β)
  have hsquare := sq_le_sq' (by have h0 : 0≤η := Real.sqrt_nonneg _; linarith [τ.property] : -((τ:ℝ)/4)≤η) hη
  have hsum : 3*(η^2+(β:ℝ)*(K*F.val.prismCount:ℕ))≤(τ:ℝ)^2 := by
    nlinarith only [hsquare,hscaled,hscale,sq_nonneg (τ:ℝ)]
  have hbudget : η^2+(β:ℝ)*(K*F.val.prismCount:ℕ)≤(β:ℝ)*B := by
    rw [hscale]
    linarith [sq_nonneg (τ:ℝ)]
  obtain ⟨hex, hall⟩ := oneDimModel_budgetSearch_internal p k Cg Cr P hP F f x hf gStar hbase C hC τ B hτ hB
  obtain ⟨out,hout⟩ := hex
  refine ⟨⟨out,fun z => hout z.val z.property⟩,?_⟩
  intro out hout start time jump space cost paths score
  obtain ⟨hfine,_,hscore⟩ := hK domain roots T p k Cr P hP F C hC x hx f hf β hβ B out hout hbudget
  obtain ⟨hmin,hover⟩ := hall out (fun z hz => hout ⟨z,hz⟩)
  rcases hmin with hnone | ⟨A,hA,_,hAmin⟩
  · exact False.elim (Set.notMem_empty _ (hnone.1 ▸ hfine))
  · refine ⟨⟨A,hA,hAmin⟩,?_⟩
    intro Q hQ hQmin
    have hpass : score Q≤τ^2 := by exact_mod_cast (hscore Q hQ hQmin).trans hsum
    exact ⟨hpass,hover Q hQ hpass⟩

end SpaceTimeOptimality.Optimality
