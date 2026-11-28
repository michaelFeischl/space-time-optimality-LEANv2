module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogCommonTimeInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningCatalogInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningGradingInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingMeetPriceSumInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem data_eq_of_endpoints
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F Q : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C D : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (hD : TimePartition.IsTimeForestCatalog k P Q D)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (I : {z : ℝ × ℝ // z ∈ C}) (J : {z : ℝ × ℝ // z ∈ D}) (h : I.val=J.val) :
    heatPracticalCatalogNodeDataInternal hC u f hf I =
      heatPracticalCatalogNodeDataInternal hD u f hf J := by
  rcases I with ⟨I,hI⟩
  rcases J with ⟨J,hJ⟩
  change I=J at h
  subst J
  exact heatPracticalCatalogNode_eq_across_catalogs_internal hC hD u f hf I hI hJ

private theorem successor_boundary {T : {t : ℝ // 0<t}} (A : TimePartition T)
    {i j : Fin A.slabCount} (h : A.successor i=some j) :
    A.cut j.castSucc=A.cut i.succ := by
  unfold TimePartition.successor at h
  split at h
  · cases h
    rfl
  · contradiction

private theorem outgoing_le
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F Y : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C D : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (hD : TimePartition.IsTimeForestCatalog k P Y D)
    (A : TimePartition T)
    (hA : ∀ i : Fin A.slabCount,(A.cut i.castSucc,A.cut i.succ) ∈ C)
    (Cg : {c : ℝ // 1≤c}) (hgY : Y.IsForwardGraded Cg)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (i : Fin A.slabCount) (y : Fin Y.slabCount)
    (rightEq : Y.cut y.succ=A.cut i.succ)
    (next : ∀ j,A.successor i=some j → ∃ z,Y.successor y=some z ∧
      (A.cut j.castSucc,A.cut j.succ)=(Y.cut z.castSucc,Y.cut z.succ) ∧
        A.cut i.castSucc≤Y.cut y.castSucc) :
    let aData := fun z : Fin A.slabCount => heatPracticalCatalogNodeDataInternal hC u f hf
      ⟨(A.cut z.castSucc,A.cut z.succ),hA z⟩
    let yData := fun z : Fin Y.slabCount => heatPracticalCatalogNodeDataInternal hD u f hf
      ⟨(Y.cut z.castSucc,Y.cut z.succ),
        hD.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)⟩
    let jump := fun (Z : TimePartition T)
        (data : Fin Z.slabCount → (Fin (k.val+1) → SpatialH10 n Ω) × NNReal) (v : Fin Z.slabCount) =>
      (Z.successor v).elim 0 fun w => min (Z.slabLength v) (Z.slabLength w) *
        ‖PolynomialModule.eval (Z.cut v.succ) (heatTemporalPolynomial_ofCoeffs k.val (data v).1)-
          PolynomialModule.eval (Z.cut v.succ) (heatTemporalPolynomial_ofCoeffs k.val (data w).1)‖^2
    jump A aData i ≤ 2*Cg.val*(((k.val : ℝ)+1)^2*((aData i).2 : ℝ)+jump Y yData y) := by
  intro aData yData jump
  have hnonneg (Z : TimePartition T)
      (data : Fin Z.slabCount → (Fin (k.val+1) → SpatialH10 n Ω) × NNReal) (v) :
      0≤jump Z data v := by
    dsimp only [jump]
    cases hs : Z.successor v with
    | none => exact le_rfl
    | some w =>
      exact mul_nonneg (le_min (Z.slabLength_pos v).le (Z.slabLength_pos w).le) (sq_nonneg _)
  cases hs : A.successor i with
  | none =>
    have he : jump A aData i=0 := by simp only [jump,hs,Option.elim_none]
    rw [he]
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans Cg.property))
      (add_nonneg (mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)) (hnonneg Y yData y))
  | some j =>
    obtain ⟨z,hz,hr,hle⟩ := next j hs
    have hbound := successor_boundary A hs
    have er : (A.cut j.castSucc,A.cut j.succ)=(A.cut i.succ,A.cut j.succ) := Prod.ext hbound rfl
    have es : (Y.cut y.castSucc,Y.cut y.succ)=(Y.cut y.castSucc,A.cut i.succ) := Prod.ext rfl rightEq
    have ez : (Y.cut z.castSucc,Y.cut z.succ)=(A.cut i.succ,A.cut j.succ) := hr.symm.trans er
    have hy (w : Fin Y.slabCount) : (Y.cut w.castSucc,Y.cut w.succ)∈D :=
      hD.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩)
    have hR : (A.cut i.succ,A.cut j.succ)∈C := er ▸ hA j
    have hS : (Y.cut y.castSucc,A.cut i.succ)∈D := es ▸ hy y
    have hR' : (A.cut i.succ,A.cut j.succ)∈D := ez ▸ hy z
    have g := hgY y z hz
    change Y.cut z.succ-Y.cut z.castSucc≤Cg.val*(Y.cut y.succ-Y.cut y.castSucc) at g
    have ez1 : Y.cut z.castSucc=A.cut i.succ := congrArg Prod.fst ez
    have ez2 : Y.cut z.succ=A.cut j.succ := congrArg Prod.snd ez
    rw [ez1,ez2,rightEq] at g
    have h := heatPracticalCatalogNode_commonInterface_internal hC hD u f hf
      (A.cut i.castSucc) (Y.cut y.castSucc) (A.cut i.succ) (A.cut j.succ) hle
      (hA i) hR hS hR' Cg g
    have dr := data_eq_of_endpoints hC hC u f hf
      ⟨(A.cut i.succ,A.cut j.succ),hR⟩
      ⟨(A.cut j.castSucc,A.cut j.succ),hA j⟩ er.symm
    have ds := data_eq_of_endpoints hD hD u f hf
      ⟨(Y.cut y.castSucc,A.cut i.succ),hS⟩
      ⟨(Y.cut y.castSucc,Y.cut y.succ),hy y⟩ es.symm
    have dz := data_eq_of_endpoints hD hD u f hf
      ⟨(A.cut i.succ,A.cut j.succ),hR'⟩
      ⟨(Y.cut z.castSucc,Y.cut z.succ),hy z⟩ ez.symm
    dsimp only at h
    rw [dr,ds,dz] at h
    dsimp only [jump]
    rw [hs,hz]
    simp only [Option.elim_some,TimePartition.slabLength]
    rw [hbound,rightEq,ez1,ez2]
    exact h


/-- The whole literal temporal score on the actual common-cut partition is paid
by the original two own-catalog scores, with every interface charged once. -/
theorem heatPracticalCatalog_commonCut_score_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F Q : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (hQ : P.IsEqualMSectionRefinement k Q)
    (Cg : {c : ℝ // 1 ≤ c}) (hgF : F.IsForwardGraded Cg) (hgQ : Q.IsForwardGraded Cg)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f) (x : SpatialH10 n Ω) :
    let D := (TimePartition.exists_timeForestCatalog_of_refinement hQ).choose
    let hD : TimePartition.IsTimeForestCatalog k P Q D :=
      (TimePartition.exists_timeForestCatalog_of_refinement hQ).choose_spec
    let A := TimePartition.commonCutPartitionInternal Q F
    let hA := hC.commonCutPartition_leaves_mem_internal Q hQ
    let aData := fun i : Fin A.slabCount =>
      heatPracticalCatalogNodeDataInternal hC u f hf
        ⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩
    let fData := fun i : Fin F.slabCount =>
      heatPracticalCatalogNodeDataInternal hC u f hf
        ⟨(F.cut i.castSucc,F.cut i.succ),
          hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
    let qData := fun i : Fin Q.slabCount =>
      heatPracticalCatalogNodeDataInternal hD u f hf
        ⟨(Q.cut i.castSucc,Q.cut i.succ),
          hD.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
    let score := fun (Z : TimePartition T)
        (data : Fin Z.slabCount → (Fin (k.val+1) → SpatialH10 n Ω) × NNReal) =>
      let B := fun i => heatTemporalPolynomial_ofCoeffs k.val (data i).1
      let first : Fin Z.slabCount := ⟨0,Z.slabCount_pos⟩
      Z.slabLength first * ‖x-PolynomialModule.eval 0 (B first)‖^2 +
        (∑ i : Fin Z.slabCount, ((data i).2 : ℝ)) +
        ∑ i : Fin Z.slabCount, (Z.successor i).elim 0 fun j =>
          min (Z.slabLength i) (Z.slabLength j) *
            ‖PolynomialModule.eval (Z.cut i.succ) (B i)-
              PolynomialModule.eval (Z.cut i.succ) (B j)‖^2
    score A aData ≤ (1+2*Cg.val*((k.val : ℝ)+1)^2) *
      (score F fData+score Q qData) := by
  classical
  intro D hD A hA aData fData qData score
  let leaf := fun (Z : TimePartition T) (i : Fin Z.slabCount) => (Z.cut i.castSucc,Z.cut i.succ)
  have hF : P.IsEqualMSectionRefinement k F :=
    hC.selected_tiling_isEqualMSectionRefinement_internal F
      (fun i => hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hLam := TimePartition.independent_equalMSection_leaves_laminar_internal k P Q F hQ hF
  have supply (i : Fin A.slabCount) : ∃ z : Fin F.slabCount ⊕ Fin Q.slabCount,
      Sum.elim (leaf F) (leaf Q) z=leaf A i := by
    rcases TimePartition.common_cut_leaf_supplier_of_laminar_internal Q F A
      (TimePartition.commonCutPartitionInternal_cuts Q F) hLam i with ⟨q,hq⟩ | ⟨f,hf⟩
    · refine ⟨.inr q,?_⟩
      exact (Prod.ext ((Ioc_eq_Ioc_iff (Or.inl (A.cut_strictMono i.castSucc_lt_succ))).mp hq).1
        ((Ioc_eq_Ioc_iff (Or.inl (A.cut_strictMono i.castSucc_lt_succ))).mp hq).2).symm
    · refine ⟨.inl f,?_⟩
      exact (Prod.ext ((Ioc_eq_Ioc_iff (Or.inl (A.cut_strictMono i.castSucc_lt_succ))).mp hf).1
        ((Ioc_eq_Ioc_iff (Or.inl (A.cut_strictMono i.castSucc_lt_succ))).mp hf).2).symm
  choose owner howner using supply
  have previous (i : Fin A.slabCount) : ∃ v : Fin F.slabCount ⊕ Fin Q.slabCount,
      Sum.elim (fun f : Fin F.slabCount => F.cut f.succ)
        (fun q : Fin Q.slabCount => Q.cut q.succ) v=A.cut i.succ ∧
      ∀ j,A.successor i=some j → match v with
      | .inl y => ∃ z,F.successor y=some z ∧ leaf A j=leaf F z ∧ A.cut i.castSucc≤F.cut y.castSucc
      | .inr y => ∃ z,Q.successor y=some z ∧ leaf A j=leaf Q z ∧ A.cut i.castSucc≤Q.cut y.castSucc := by
    cases hs : A.successor i with
    | none =>
      refine ⟨owner i,?_,?_⟩
      · have he := congrArg Prod.snd (howner i)
        cases ho : owner i <;> simpa only [ho,Sum.elim_inl,Sum.elim_inr,leaf] using he
      · intro j hj
        contradiction
    | some j =>
      have he := howner j
      cases ho : owner j with
      | inl y =>
        rw [ho] at he
        change leaf F y=leaf A j at he
        have hslab : A.slab j=F.slab y := by
          change Ioc (leaf A j).1 (leaf A j).2=Ioc (leaf F y).1 (leaf F y).2
          rw [he]
        obtain ⟨yp,hyp,hr,_,hle,_,_⟩ := TimePartition.right_supplier_predecessor_internal A F
          (TimePartition.commonCutPartitionInternal_cuts_subset_right Q F) i j hs y hslab
        refine ⟨.inl yp,hr,?_⟩
        intro j' hj'
        have ej : j'=j := (Option.some.inj hj').symm
        subst j'
        exact ⟨y,hyp,he.symm,hle⟩
      | inr y =>
        rw [ho] at he
        change leaf Q y=leaf A j at he
        have hslab : A.slab j=Q.slab y := by
          change Ioc (leaf A j).1 (leaf A j).2=Ioc (leaf Q y).1 (leaf Q y).2
          rw [he]
        obtain ⟨yp,hyp,hr,_,hle,_,_⟩ := TimePartition.right_supplier_predecessor_internal A Q
          (TimePartition.commonCutPartitionInternal_cuts_subset_left Q F) i j hs y hslab
        refine ⟨.inr yp,hr,?_⟩
        intro j' hj'
        have ej : j'=j := (Option.some.inj hj').symm
        subst j'
        exact ⟨y,hyp,he.symm,hle⟩
  choose prev hprev hnext using previous
  let localPrice := fun {Z : TimePartition T}
    (data : Fin Z.slabCount → (Fin (k.val+1) → SpatialH10 n Ω) × NNReal) i => ((data i).2 : ℝ)
  let jump := fun (Z : TimePartition T)
      (data : Fin Z.slabCount → (Fin (k.val+1) → SpatialH10 n Ω) × NNReal) (i : Fin Z.slabCount) =>
    (Z.successor i).elim 0 fun j => min (Z.slabLength i) (Z.slabLength j) *
      ‖PolynomialModule.eval (Z.cut i.succ) (heatTemporalPolynomial_ofCoeffs k.val (data i).1)-
        PolynomialModule.eval (Z.cut i.succ) (heatTemporalPolynomial_ofCoeffs k.val (data j).1)‖^2
  let first := fun Z : TimePartition T => (⟨0,Z.slabCount_pos⟩ : Fin Z.slabCount)
  let initial := fun (Z : TimePartition T)
      (data : Fin Z.slabCount → (Fin (k.val+1) → SpatialH10 n Ω) × NNReal) =>
    Z.slabLength (first Z) * ‖x-PolynomialModule.eval 0
      (heatTemporalPolynomial_ofCoeffs k.val (data (first Z)).1)‖^2
  have initial_nonneg (Z : TimePartition T) (data) : 0 ≤ initial Z data :=
    mul_nonneg (Z.slabLength_pos _).le (sq_nonneg _)
  have jump_nonneg (Z : TimePartition T) (data) (i) : 0≤jump Z data i := by
    dsimp only [jump]
    cases hs : Z.successor i with
    | none => exact le_rfl
    | some j => exact mul_nonneg (le_min (Z.slabLength_pos _).le (Z.slabLength_pos _).le) (sq_nonneg _)
  have agreement (i : Fin A.slabCount) : aData i=Sum.elim fData qData (owner i) := by
    have he := howner i
    cases ho : owner i with
    | inl y =>
      rw [ho] at he
      exact data_eq_of_endpoints hC hC u f hf _ _ he.symm
    | inr y =>
      rw [ho] at he
      exact data_eq_of_endpoints hC hD u f hf _ _ he.symm
  have init_le : initial A aData≤ initial F fData+initial Q qData := by
    have he := howner (first A)
    have hd := agreement (first A)
    have h0 : (leaf A (first A)).1=0 := A.cut_zero
    cases ho : owner (first A) with
    | inl y =>
      rw [ho] at he hd
      change leaf F y=leaf A (first A) at he
      change aData (first A)=fData y at hd
      have hy0 : F.cut y.castSucc=0 := (congrArg Prod.fst he).trans h0
      have hy : y=first F := Fin.ext (congrArg (fun z : Fin (F.slabCount+1) => z.val)
        (F.cut_strictMono.injective (hy0.trans F.cut_zero.symm)))
      have hlen : A.slabLength (first A)=F.slabLength y := by
        change (leaf A (first A)).2-(leaf A (first A)).1=(leaf F y).2-(leaf F y).1
        rw [he]
      have hi : initial A aData=initial F fData := by
        dsimp only [initial]
        rw [hlen,hd,hy]
      exact hi.le.trans (le_add_of_nonneg_right (initial_nonneg Q qData))
    | inr y =>
      rw [ho] at he hd
      change leaf Q y=leaf A (first A) at he
      change aData (first A)=qData y at hd
      have hy0 : Q.cut y.castSucc=0 := (congrArg Prod.fst he).trans h0
      have hy : y=first Q := Fin.ext (congrArg (fun z : Fin (Q.slabCount+1) => z.val)
        (Q.cut_strictMono.injective (hy0.trans Q.cut_zero.symm)))
      have hlen : A.slabLength (first A)=Q.slabLength y := by
        change (leaf A (first A)).2-(leaf A (first A)).1=(leaf Q y).2-(leaf Q y).1
        rw [he]
      have hi : initial A aData=initial Q qData := by
        dsimp only [initial]
        rw [hlen,hd,hy]
      exact hi.le.trans (le_add_of_nonneg_left (initial_nonneg F fData))
  have hl (i : Fin A.slabCount) : localPrice aData i≤Sum.elim (localPrice fData) (localPrice qData) (owner i) := by
    have he := agreement i
    cases ho : owner i <;> rw [ho] at he <;> exact (congrArg (fun r => (r.2 : ℝ)) he).le
  have hj (i : Fin A.slabCount) : jump A aData i≤2*Cg.val*(((k.val : ℝ)+1)^2*localPrice aData i+
      Sum.elim (jump F fData) (jump Q qData) (prev i)) := by
    have hr := hprev i
    cases ho : prev i with
    | inl y =>
      rw [ho] at hr
      apply outgoing_le hC hC A hA Cg hgF u f hf i y hr
      intro j hs
      simpa only [ho] using hnext i j hs
    | inr y =>
      rw [ho] at hr
      apply outgoing_le hC hD A hA Cg hgQ u f hf i y hr
      intro j hs
      simpa only [ho] using hnext i j hs
  have hs := TimePartition.temporalMeet_sum_le_internal (A:=A) (F:=F) (Q:=Q)
    (localPrice aData) (jump A aData) (localPrice fData) (jump F fData) (localPrice qData) (jump Q qData)
    (fun _ => NNReal.coe_nonneg _) (fun _ => NNReal.coe_nonneg _) (jump_nonneg F fData) (jump_nonneg Q qData)
    owner prev (fun i => by
      have he := congrArg Prod.snd (howner i)
      cases ho : owner i <;> simpa only [ho,Sum.elim_inl,Sum.elim_inr,leaf] using he) hprev
    (initial A aData) (initial F fData) (initial Q qData) Cg.val (((k.val : ℝ)+1)^2)
    (initial_nonneg F fData) (initial_nonneg Q qData) Cg.property
    (by nlinarith only [(Nat.cast_nonneg k.val : (0:ℝ)≤k.val),sq_nonneg (k.val : ℝ)]) init_le hl hj
  exact hs


end SpaceTimeOptimality.Optimality
