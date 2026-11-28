module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleTestInternal

/-! A genuine spatial H¹₀ test equal to the two-cell affine nodal hat
times a prescribed jump, with both physical branches and derivatives. -/

@[expose] public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]

noncomputable def SpatialInterval.faceHatBranchPolynomialInternal (c : SpatialInterval) (m : ℝ) (left : Bool) : ℝ[X] :=
  if left then C (m/(c.right-c.left))*(X-C c.left) else C (m/(c.right-c.left))*(C c.right-X)

theorem SpatialInterval.faceHatBranch_endpoints_internal (c : SpatialInterval) (m : ℝ) :
    let L := c.faceHatBranchPolynomialInternal m true
    let R := c.faceHatBranchPolynomialInternal m false
    L.eval c.left=0 ∧ L.eval c.right=m ∧ R.eval c.left=m ∧ R.eval c.right=0 := by
  have h := (sub_pos.mpr c.left_lt_right).ne'
  simp [SpatialInterval.faceHatBranchPolynomialInternal,div_mul_cancel₀ _ h]

private theorem clamped_pair (l r : SpatialInterval) (hm : l.right=r.left) (m t : ℝ) :
    let L := l.faceHatBranchPolynomialInternal m true
    let R := r.faceHatBranchPolynomialInternal m false
    l.cellClampedPrimitiveInternal L t+r.cellClampedPrimitiveInternal R t=
      (Ioc l.left l.right).indicator L.eval t+(Ioc r.left r.right).indicator R.eval t := by
  intro L R
  obtain ⟨ha,hb,_,_⟩ := l.faceHatBranch_endpoints_internal m
  obtain ⟨_,_,hc,hd⟩ := r.faceHatBranch_endpoints_internal m
  change L.eval l.left=0 at ha
  change L.eval l.right=m at hb
  change R.eval r.left=m at hc
  change R.eval r.right=0 at hd
  have hLR : l.right≤r.left := hm.le
  by_cases h₁ : t≤l.left
  · have h₂ := h₁.trans l.left_lt_right.le
    have h₃ := h₂.trans hLR
    have h₄ := h₃.trans r.left_lt_right.le
    simp [SpatialInterval.cellClampedPrimitiveInternal,min_eq_left h₂,min_eq_left h₄,max_eq_left h₁,max_eq_left h₃,not_lt.mpr h₁,not_lt.mpr h₃]
  by_cases h₂ : t≤l.right
  · have h₃ := h₂.trans hLR
    have h₄ := h₃.trans r.left_lt_right.le
    simp [SpatialInterval.cellClampedPrimitiveInternal,min_eq_left h₂,min_eq_left h₄,max_eq_right (le_of_not_ge h₁),max_eq_left h₃,ha,h₂,lt_of_not_ge h₁,not_lt.mpr h₃]
  have h₃ : r.left<t := hm ▸ lt_of_not_ge h₂
  by_cases h₄ : t≤r.right
  · simp [SpatialInterval.cellClampedPrimitiveInternal,min_eq_right (le_of_not_ge h₂),min_eq_left h₄,max_eq_right l.left_lt_right.le,max_eq_right h₃.le,ha,hb,hc,h₂,h₃,h₄]
  · simp [SpatialInterval.cellClampedPrimitiveInternal,min_eq_right (le_of_not_ge h₂),min_eq_right (le_of_not_ge h₄),max_eq_right l.left_lt_right.le,max_eq_right r.left_lt_right.le,ha,hb,hc,hd,h₂,h₄]

/-- Both branch traces equal the specified jump at the shared endpoint.
The returned nominal H¹₀ field has the two affine branch values and
their signed derivative values on the shared pair of real cells. -/
theorem SpatialInterval.exists_faceHatTest_internal (l r : SpatialInterval)
    (hD : D.left≤l.left ∧ r.right≤D.right) (hm : l.right=r.left) (m : ℝ) :
    let L := l.faceHatBranchPolynomialInternal m true
    let R := r.faceHatBranchPolynomialInternal m false
    ∃ v : SpatialH10 n₁ D.openDomain,
      (⇑(D.h10CoordinateValueInternal v)=ᵐ[volume.restrict (Ioo D.left D.right)]
        fun t => (Ioc l.left l.right).indicator L.eval t+(Ioc r.left r.right).indicator R.eval t) ∧
      (⇑(D.h10CoordinateDerivativeInternal v)=ᵐ[volume.restrict (Ioo D.left D.right)]
        fun t => (Ioc l.left l.right).indicator L.derivative.eval t+(Ioc r.left r.right).indicator R.derivative.eval t) := by
  intro L R
  let c := fun s : Bool => if s then r else l
  let q := fun s : Bool => if s then R else L
  have hc (s) : D.left≤(c s).left ∧ (c s).right≤D.right := by
    cases s
    · exact ⟨hD.1,hm.le.trans (r.left_lt_right.le.trans hD.2)⟩
    · exact ⟨hD.1.trans (l.left_lt_right.le.trans hm.le),hD.2⟩
  obtain ⟨_,_,hR₁,hR₂⟩ := r.faceHatBranch_endpoints_internal m
  obtain ⟨hL₁,hL₂,_,_⟩ := l.faceHatBranch_endpoints_internal m
  have hsum : (∑ i : Bool,((q i).eval (c i).right-(q i).eval (c i).left))=0 := by
    simp [Fintype.sum_bool,c,q,L,R,hR₁,hR₂,hL₁,hL₂]
  obtain ⟨v,hd,hv⟩ := D.exists_cellPolynomialTest_internal c q hc hsum
  refine ⟨v,hv.trans ?_,hd.trans ?_⟩
  · exact Filter.Eventually.of_forall fun t => by simpa only [Fintype.sum_bool,c,q,Bool.false_eq_true,ite_false,ite_true,add_comm] using clamped_pair l r hm m t
  · exact Filter.Eventually.of_forall fun t => by simp [Fintype.sum_bool,c,q,SpatialInterval.cellZeroDerivativeInternal,add_comm]

end SpaceTimeOptimality.Optimality
