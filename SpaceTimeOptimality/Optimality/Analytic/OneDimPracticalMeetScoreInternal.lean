module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalMeetChargeInternal

/-! The full practical price on a common time partition, summed over
the physical leaves and interfaces of its two supplying histories. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

private theorem first_purchase_index (A : TimePartition T) (i : Fin A.slabCount)
    (hi : (A.timePriceLeafInternal i).1=0) : i=⟨0,A.slabCount_pos⟩ := by
  have e := A.cut_strictMono.injective (hi.trans A.cut_zero.symm)
  exact Fin.ext (congrArg (fun z : Fin (A.slabCount+1) => z.val) e)

/-- Evaluate the temporal part of the practical price on a chosen
catalog with a fixed global field and resolved initial value. -/
@[expose] noncomputable def oneDimPracticalTemporalScoreInternal {D : SpatialInterval}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F : TimePartition T} {k : {q : ℕ // 2≤q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C) (A : TimePartition T)
    (u : Lp (SpatialH10 ⟨1,Nat.zero_lt_one⟩ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨1,Nat.zero_lt_one⟩ D.openDomain T P f)
    (x : SpatialH10 ⟨1,Nat.zero_lt_one⟩ D.openDomain) (β : NNReal) : ℝ :=
  A.tilingPrice (oneDimPracticalInitialPriceInternal hC u f hf x) (fun z => (oneDimPracticalTimeNodeInternal hC u f hf z).2)
    (fun _ => 0) (oneDimPracticalInterfacePriceInternal hC u f hf) (fun _ => 0) β

variable {D : SpatialInterval} [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F Q : TimePartition T} {k : {q : ℕ // 2≤q}} {C B : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})

theorem oneDimPracticalTimeMeet_score_of_suppliers_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C) (hB : TimePartition.IsTimeForestCatalog k P Q B)
    (A : TimePartition T) (hA : ∀ i,A.timePriceLeafInternal i∈C)
    (Cg : {c : ℝ // 1≤c}) (hgF : F.IsForwardGraded Cg) (hgQ : Q.IsForwardGraded Cg)
    (owner prev : Fin A.slabCount → Fin F.slabCount ⊕ Fin Q.slabCount)
    (howner : ∀ i,Sum.elim F.timePriceLeafInternal Q.timePriceLeafInternal (owner i)=A.timePriceLeafInternal i)
    (hprev : ∀ i,Sum.elim (fun f : Fin F.slabCount => F.cut f.succ) (fun q : Fin Q.slabCount => Q.cut q.succ) (prev i)=A.cut i.succ)
    (next : ∀ i j,A.successor i=some j → match prev i with
      | .inl y => ∃ z,F.successor y=some z ∧ A.timePriceLeafInternal j=F.timePriceLeafInternal z ∧ (A.timePriceLeafInternal i).1≤(F.timePriceLeafInternal y).1
      | .inr y => ∃ z,Q.successor y=some z ∧ A.timePriceLeafInternal j=Q.timePriceLeafInternal z ∧ (A.timePriceLeafInternal i).1≤(Q.timePriceLeafInternal y).1)
    (u : Lp (SpatialH10 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f) (x : SpatialH10 n₁ D.openDomain) (β : NNReal) :
    oneDimPracticalTemporalScoreInternal hC A u f hf x β≤(1+2*Cg.val*((k.val:ℝ)+1)^2)*
      (oneDimPracticalTemporalScoreInternal hC F u f hf x β+oneDimPracticalTemporalScoreInternal hB Q u f hf x β) := by
  let first := fun Z : TimePartition T => (⟨0,Z.slabCount_pos⟩ : Fin Z.slabCount)
  let la := fun i => ((oneDimPracticalTimeNodeInternal hC u f hf (A.timePriceLeafInternal i)).2:ℝ)
  let lf := fun i => ((oneDimPracticalTimeNodeInternal hC u f hf (F.timePriceLeafInternal i)).2:ℝ)
  let lq := fun i => ((oneDimPracticalTimeNodeInternal hB u f hf (Q.timePriceLeafInternal i)).2:ℝ)
  let ja := oneDimMeetOutgoingPriceInternal hC u f hf A
  let jf := oneDimMeetOutgoingPriceInternal hC u f hf F
  let jq := oneDimMeetOutgoingPriceInternal hB u f hf Q
  let sa := (oneDimPracticalInitialPriceInternal hC u f hf x (A.timePriceLeafInternal (first A)):ℝ)
  let sf := (oneDimPracticalInitialPriceInternal hC u f hf x (F.timePriceLeafInternal (first F)):ℝ)
  let sq := (oneDimPracticalInitialPriceInternal hB u f hf x (Q.timePriceLeafInternal (first Q)):ℝ)
  have af : 0≤sf := NNReal.coe_nonneg _
  have aq : 0≤sq := NNReal.coe_nonneg _
  have leafQ (i : Fin Q.slabCount) : Q.timePriceLeafInternal i∈B :=
    hB.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have start : sa≤sf+sq := by
    have h := howner (first A)
    have h0 : (A.timePriceLeafInternal (first A)).1=0 := A.cut_zero
    cases h₀ : owner (first A) with
    | inl i =>
      rw [h₀] at h
      change F.timePriceLeafInternal i=A.timePriceLeafInternal (first A) at h
      have ei := first_purchase_index F i ((congrArg Prod.fst h).trans h0)
      have e : sa=sf := by dsimp only [sa,sf]; rw [← h,ei]
      exact e.le.trans (le_add_of_nonneg_right aq)
    | inr i =>
      rw [h₀] at h
      change Q.timePriceLeafInternal i=A.timePriceLeafInternal (first A) at h
      have ei := first_purchase_index Q i ((congrArg Prod.fst h).trans h0)
      let b := (A.timePriceLeafInternal (first A)).2
      have el : A.timePriceLeafInternal (first A)=(0,b) := Prod.ext h0 rfl
      have eqQ : Q.timePriceLeafInternal (first Q)=(0,b) := by
        have eh := h.trans el
        rw [ei] at eh
        exact eh
      have e : sa=sq := by
        dsimp only [sa,sq]
        rw [el,eqQ]
        exact oneDimPracticalInitialPrice_catalog_agreement_internal hC u f hf hB x b (el ▸ hA _) (eqQ ▸ leafQ _)
      exact e.le.trans (le_add_of_nonneg_left af)
  have hs := TimePartition.temporalMeet_sum_le_internal (A:=A) (F:=F) (Q:=Q) la ja lf jf lq jq
    (fun _ => NNReal.coe_nonneg _) (fun _ => NNReal.coe_nonneg _) (fun _ => NNReal.coe_nonneg _) (fun _ => NNReal.coe_nonneg _)
    owner prev (fun i => by
      have h := congrArg Prod.snd (howner i)
      cases ho : owner i <;> simpa only [ho,Sum.elim_inl,Sum.elim_inr,TimePartition.timePriceLeafInternal] using h) hprev
    sa sf sq Cg.val (((k.val:ℝ)+1)^2) af aq Cg.property (by nlinarith [(Nat.cast_nonneg k.val : (0:ℝ)≤k.val),sq_nonneg (k.val:ℝ)]) start
  have hl (i) : la i≤Sum.elim lf lq (owner i) := by
    have h := howner i
    cases ho : owner i with
    | inl y =>
      rw [ho] at h
      change F.timePriceLeafInternal y=A.timePriceLeafInternal i at h
      dsimp only [la,lf,Sum.elim_inl]; rw [h]
    | inr y =>
      rw [ho] at h
      change Q.timePriceLeafInternal y=A.timePriceLeafInternal i at h
      dsimp only [la,lq,Sum.elim_inr]
      rw [← h,oneDimPracticalTimeNode_eq_across_catalogs_internal hC f hf u hB _ (h.symm ▸ hA i) (leafQ y)]
  have hj (i) : ja i≤2*Cg.val*(((k.val:ℝ)+1)^2*la i+Sum.elim jf jq (prev i)) := by
    have h := hprev i
    cases ho : prev i with
    | inl y =>
      rw [ho] at h
      apply oneDimPracticalMeet_outgoingCharge_internal hC u f hf hC A hA Cg hgF i y h
      intro j hj
      simpa only [ho] using next i j hj
    | inr y =>
      rw [ho] at h
      apply oneDimPracticalMeet_outgoingCharge_internal hC u f hf hB A hA Cg hgQ i y h
      intro j hj
      simpa only [ho] using next i j hj
  unfold oneDimPracticalTemporalScoreInternal
  rw [A.tilingPrice_temporal_real_internal,F.tilingPrice_temporal_real_internal,Q.tilingPrice_temporal_real_internal]
  exact hs hl hj

end SpaceTimeOptimality.Optimality
