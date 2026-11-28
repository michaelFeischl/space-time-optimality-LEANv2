module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalCommonInterfaceInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingMeetPriceSumInternal

/-! Charges of a meet slab and its outgoing interface are tied to
the physical supplying leaves in the two time forests. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F Y : TimePartition T} {k : {q : ℕ // 2≤q}} {C C' : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})

/-- The two physical endpoints of a specific leaf. -/
def TimePartition.timePriceLeafInternal (A : TimePartition T) (i : Fin A.slabCount) : ℝ × ℝ :=
  (A.cut i.castSucc,A.cut i.succ)

private theorem successorBoundary (A : TimePartition T) {i j : Fin A.slabCount} (h : A.successor i=some j) :
    (A.timePriceLeafInternal j).1=(A.timePriceLeafInternal i).2 := by
  unfold TimePartition.successor at h
  split at h
  · cases h
    rfl
  · contradiction

variable (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u : Lp (SpatialH10 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)

noncomputable def oneDimMeetOutgoingPriceInternal (A : TimePartition T) (i : Fin A.slabCount) : ℝ :=
  ((A.successor i).elim 0 fun j => oneDimPracticalInterfacePriceInternal hC u f hf
    (A.timePriceLeafInternal i) (A.timePriceLeafInternal j) : NNReal)

theorem oneDimPracticalInitialPrice_catalog_agreement_internal
    (hY : TimePartition.IsTimeForestCatalog k P Y C') (x : SpatialH10 n₁ D.openDomain) (b : ℝ)
    (hI : (0,b)∈C) (hI' : (0,b)∈C') :
    (oneDimPracticalInitialPriceInternal hC u f hf x (0,b):ℝ) =
      (oneDimPracticalInitialPriceInternal hY u f hf x (0,b):ℝ) := by
  rw [oneDimPracticalInitialPriceInternal_eq hC u f hf x b hI,oneDimPracticalInitialPriceInternal_eq hY u f hf x b hI',
    oneDimPracticalTimeNode_eq_across_catalogs_internal hC f hf u hY (0,b) hI hI']

theorem oneDimPracticalMeet_outgoingCharge_internal
    (hY : TimePartition.IsTimeForestCatalog k P Y C') (A : TimePartition T)
    (hA : ∀ i : Fin A.slabCount,A.timePriceLeafInternal i∈C)
    (Cg : {c : ℝ // 1≤c}) (hg : Y.IsForwardGraded Cg) (i : Fin A.slabCount) (y : Fin Y.slabCount)
    (rightEq : (Y.timePriceLeafInternal y).2=(A.timePriceLeafInternal i).2)
    (next : ∀ j,A.successor i=some j → ∃ z,Y.successor y=some z ∧ A.timePriceLeafInternal j=Y.timePriceLeafInternal z ∧
      (A.timePriceLeafInternal i).1≤(Y.timePriceLeafInternal y).1) :
    oneDimMeetOutgoingPriceInternal hC u f hf A i≤2*Cg.val*(((k.val:ℝ)+1)^2*
      ((oneDimPracticalTimeNodeInternal hC u f hf (A.timePriceLeafInternal i)).2:ℝ)+
      oneDimMeetOutgoingPriceInternal hY u f hf Y y) := by
  have hleaf (z : Fin Y.slabCount) : Y.timePriceLeafInternal z∈C' :=
    hY.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)
  unfold oneDimMeetOutgoingPriceInternal
  cases hs : A.successor i with
  | none =>
    simp only [Option.elim_none,NNReal.coe_zero]
    have hc : 0≤Cg.val := zero_le_one.trans Cg.property
    positivity
  | some j =>
    obtain ⟨z,hs',hr,hle⟩ := next j hs
    rw [hs']
    simp only [Option.elim_some]
    let L := A.timePriceLeafInternal i
    let R := A.timePriceLeafInternal j
    let S := Y.timePriceLeafInternal y
    have hrA : R.1=L.2 := successorBoundary A hs
    have el : A.timePriceLeafInternal i=(L.1,L.2) := rfl
    have er : A.timePriceLeafInternal j=(L.2,R.2) := by change R=(_,R.2); rw [← hrA]
    have es : Y.timePriceLeafInternal y=(S.1,L.2) := by change S=(_,L.2); rw [← rightEq]
    have ez : Y.timePriceLeafInternal z=(L.2,R.2) := hr.symm.trans er
    have gr := hg y z hs'
    change (Y.timePriceLeafInternal z).2-(Y.timePriceLeafInternal z).1≤
      Cg.val*((Y.timePriceLeafInternal y).2-(Y.timePriceLeafInternal y).1) at gr
    rw [ez,es] at gr
    rw [el,er,es,ez]
    exact oneDimPracticalTimePrice_commonInterface_internal hC hY u f hf L.1 S.1 L.2 R.2 hle
      (el ▸ hA i) (er ▸ hA j) (es ▸ hleaf y) (ez ▸ hleaf z) Cg.val Cg.property gr

end SpaceTimeOptimality.Optimality
