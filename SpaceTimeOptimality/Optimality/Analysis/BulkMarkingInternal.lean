module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismCount
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Finite time/prism marking algebra for the squared bulk criterion. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A physical prism is a slab together with an index into that slab's
actual finite list of spatial leaf cells. -/
noncomputable abbrev OneDimSpaceTimeMesh.PrismTag
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd) :=
  Σ i : Fin Q.time.slabCount, Fin (Q.spatial i).cells.length

/-- The disjoint union of actual time-slab and physical-prism tags. -/
noncomputable abbrev OneDimSpaceTimeMesh.BulkTag
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd) :=
  Fin Q.time.slabCount ⊕ Q.PrismTag

/-- Input squared indicators attached to the actual disjoint time/prism tags. -/
def OneDimSpaceTimeMesh.bulkWeight
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ) :
    Q.BulkTag → ℝ := Sum.elim ηtSq ηxSq

/-- The manuscript's global **squared** estimator mass as a finite sum. -/
noncomputable def OneDimSpaceTimeMesh.bulkTotalSq
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ) : ℝ :=
  ∑ tag : Q.BulkTag, Q.bulkWeight ηtSq ηxSq tag

/-- Selected squared mass for any union of time and prism tags. -/
noncomputable def OneDimSpaceTimeMesh.bulkMarkedSq
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ)
    (M : Finset Q.BulkTag) : ℝ :=
  ∑ tag ∈ M, Q.bulkWeight ηtSq ηxSq tag

theorem OneDimSpaceTimeMesh.bulkTotalSq_eq
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ) :
    Q.bulkTotalSq ηtSq ηxSq =
      (∑ i : Fin Q.time.slabCount, ηtSq i) +
        ∑ i : Fin Q.time.slabCount,
          ∑ cell : Fin (Q.spatial i).cells.length, ηxSq ⟨i, cell⟩ := by
  simp only [OneDimSpaceTimeMesh.bulkTotalSq, OneDimSpaceTimeMesh.bulkWeight,
    Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr]

/-- Two source marking sets form one tagged mark, with exactly the two
squared-mass sums printed in the bulk criterion. -/
theorem OneDimSpaceTimeMesh.bulkMarkedSq_disjSum
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ)
    (Mt : Finset (Fin Q.time.slabCount)) (Mx : Finset Q.PrismTag) :
    Q.bulkMarkedSq ηtSq ηxSq (Mt.disjSum Mx) =
      (∑ i ∈ Mt, ηtSq i) + ∑ q ∈ Mx, ηxSq q := by
  simp only [OneDimSpaceTimeMesh.bulkMarkedSq, OneDimSpaceTimeMesh.bulkWeight,
    Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

/-- The source bulk predicate uses `θ` times the sum of squared indicators,
not `θ²` times that sum. -/
def OneDimSpaceTimeMesh.IsBulkMarking
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ)
    (θ : ℝ) (M : Finset Q.BulkTag) : Prop :=
  θ * Q.bulkTotalSq ηtSq ηxSq ≤ Q.bulkMarkedSq ηtSq ηxSq M

/-- Marking every actual time and prism tag meets the bulk criterion. -/
theorem OneDimSpaceTimeMesh.bulkMarking_all
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ)
    (θ : ℝ) (hθ : θ ≤ 1)
    (ht : ∀ i, 0 ≤ ηtSq i) (hx : ∀ q, 0 ≤ ηxSq q) :
    Q.IsBulkMarking ηtSq ηxSq θ Finset.univ := by
  have htotal : 0 ≤ Q.bulkTotalSq ηtSq ηxSq := by
    unfold OneDimSpaceTimeMesh.bulkTotalSq
    apply Finset.sum_nonneg
    intro tag _
    cases tag with
    | inl i => exact ht i
    | inr q => exact hx q
  simpa only [OneDimSpaceTimeMesh.IsBulkMarking,
    OneDimSpaceTimeMesh.bulkMarkedSq, OneDimSpaceTimeMesh.bulkTotalSq] using
      (mul_le_of_le_one_left htotal hθ)

/-- A legal mark carries positive squared mass when the total mass and
bulk fraction are positive. -/
theorem OneDimSpaceTimeMesh.bulkMarkedSq_pos_of_legal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ)
    (θ : ℝ) (M : Finset Q.BulkTag)
    (hθ : 0 < θ) (htotal : 0 < Q.bulkTotalSq ηtSq ηxSq)
    (hbulk : Q.IsBulkMarking ηtSq ηxSq θ M) :
    0 < Q.bulkMarkedSq ηtSq ηxSq M :=
  (mul_pos hθ htotal).trans_le hbulk

theorem OneDimSpaceTimeMesh.bulkMarking_exists
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ)
    (θ : ℝ) (_hθ : 0 < θ) (hθle : θ ≤ 1)
    (ht : ∀ i, 0 ≤ ηtSq i) (hx : ∀ q, 0 ≤ ηxSq q) :
    ∃ M : Finset Q.BulkTag, Q.IsBulkMarking ηtSq ηxSq θ M :=
  ⟨Finset.univ, Q.bulkMarking_all ηtSq ηxSq θ hθle ht hx⟩

/-- With the source parameter ranges, the exact bulk reduction coefficient
lies in `[0,1)`. -/
theorem bulkMarking_contractionFactor_mem_Ico (θ q : ℝ)
    (hθ : 0 < θ) (hθle : θ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ 1 - θ * (1 - q) ∧ 1 - θ * (1 - q) < 1 := by
  have hd : 0 < 1-q := by linarith
  have hupper : θ * (1-q) ≤ 1-q := mul_le_of_le_one_left hd.le hθle
  constructor
  · linarith
  · nlinarith [mul_pos hθ hd]

/-- Any legal bulk mark converts pointwise marked contraction `q` and
unmarked nonincrease into the exact combined factor `1-θ(1-q)`.
The `after` value at an old tag represents the aggregate of the new
descendant squared indicators charged to that tag. -/
theorem OneDimSpaceTimeMesh.bulkMarked_contraction
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (ηtSq : Fin Q.time.slabCount → ℝ) (ηxSq : Q.PrismTag → ℝ)
    (after : Q.BulkTag → ℝ) (M : Finset Q.BulkTag)
    (θ q : ℝ) (hq1 : q < 1)
    (hbulk : Q.IsBulkMarking ηtSq ηxSq θ M)
    (hmarked : ∀ a ∈ M, after a ≤ q * Q.bulkWeight ηtSq ηxSq a)
    (hunmarked : ∀ a ∉ M, after a ≤ Q.bulkWeight ηtSq ηxSq a) :
    (∑ a : Q.BulkTag, after a) ≤
      (1 - θ * (1 - q)) * Q.bulkTotalSq ηtSq ηxSq := by
  classical
  let old := Q.bulkWeight ηtSq ηxSq
  have hq : 0 ≤ 1 - q := by linarith
  have hpoint (a : Q.BulkTag) :
      after a ≤ old a - (1-q) * (if a ∈ M then old a else 0) := by
    by_cases ha : a ∈ M
    · simp only [ha, ↓reduceIte]
      have hh := hmarked a ha
      nlinarith
    · simpa only [ha, ↓reduceIte, mul_zero, sub_zero, old] using hunmarked a ha
  have hsum : (∑ a : Q.BulkTag, after a) ≤
      ∑ a : Q.BulkTag, (old a - (1-q) * (if a ∈ M then old a else 0)) :=
    Finset.sum_le_sum (fun a _ => hpoint a)
  have hsumEq : (∑ a : Q.BulkTag,
      (old a - (1-q) * (if a ∈ M then old a else 0))) =
      Q.bulkTotalSq ηtSq ηxSq - (1-q) * Q.bulkMarkedSq ηtSq ηxSq M := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem_eq]
    rfl
  have hscaled : (1-q) * (θ * Q.bulkTotalSq ηtSq ηxSq) ≤
      (1-q) * Q.bulkMarkedSq ηtSq ηxSq M :=
    mul_le_mul_of_nonneg_left hbulk hq
  rw [hsumEq] at hsum
  nlinarith [hscaled]

end SpaceTimeOptimality.Optimality
