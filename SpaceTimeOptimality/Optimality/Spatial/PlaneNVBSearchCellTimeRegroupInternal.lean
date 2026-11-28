module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellIntegratedBestInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatComparisonTimePartitionIntegralInternal

/-! An arbitrary candidate time tiling regroups the integrated physical
price and the actually retained fine leaves along the same time partition. -/

public section

open Set MeasureTheory TopologicalSpace Classical

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (S : Fin K.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (parent : Fin I.slabCount → Fin K.slabCount) (ht : ∀ i,I.slab i⊆K.slab (parent i))

include ht

theorem planeNVBSearchCell_fullPrice_retile_internal :
    (∑ s,(planeNVBSearchCellForestPriceInternal I M j p x hx f K s (S s) : ℝ))=
      ∑ i,(planeNVBSearchCellForestPriceInternal I M j p x hx f I i (S (parent i)) : ℝ) := by
  let g := planeNVBSearchCellFineGradientInternal I M j p x hx f
  let D := fun n => planeNVBSearchCellErrorOperatorInternal (a.nodeTriangle n) (a.searchCellMeasure_le_domain_internal n)
    ((a.nodeTriangle n).searchGradientProjectorInternal p.val)
  let V := fun n => planeNVBSearchCellErrorOperatorInternal (a.nodeTriangle n) (a.searchCellMeasure_le_domain_internal n)
    ((a.nodeTriangle n).searchValueProjectorInternal p.val)
  let A := fun n => volume.real (a.nodeTriangle n).triangle.closedInterior
  let d := fun n (t : ℝ) => ‖D n (g t)‖^2+A n*‖V n (f t)‖^2
  have hG (n) := ((D n).comp_memLp' (Lp.memLp g)).integrable_norm_pow (p:=2) (by decide)
  have hF (n) := ((V n).comp_memLp' (Lp.memLp f)).integrable_norm_pow (p:=2) (by decide)
  have hi (n) : Integrable (d n) (volume.restrict (Ioo 0 T.val)) := (hG n).add ((hF n).const_mul (A n))
  let φ := fun s (t : ℝ) => ∑ l : Fin (S s).val.leafNodes.length,d ((S s).val.leafNodes.get l) t
  have hφ (s) : Integrable (φ s) (volume.restrict (Ioo 0 T.val)) :=
    integrable_finsetSum Finset.univ (fun l _ => hi ((S s).val.leafNodes.get l))
  have eqf (U : TimePartition T) (i : Fin U.slabCount) (s : Fin K.slabCount) :
      (planeNVBSearchCellForestPriceInternal I M j p x hx f U i (S s) : ℝ)=∫ t in U.slab i,φ s t := by
    have hμ : volume.restrict (U.slab i)≤volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal]; exact heatTimeSlabMeasure_le_global_internal _ _ _
    unfold planeNVBSearchCellForestPriceInternal
    rw [NNReal.coe_sum,show (∫ t in U.slab i,φ s t)=_ from
      integral_finsetSum Finset.univ (fun l _ => (hi ((S s).val.leafNodes.get l)).mono_measure hμ)]
    apply Finset.sum_congr rfl
    intro l _
    let n := (S s).val.leafNodes.get l
    rw [planeNVBSearchCellPrice_eq_internal]
    change _=∫ t,‖D n (g t)‖^2+A n*‖V n (f t)‖^2 ∂volume.restrict (U.slab i)
    have ha : Integrable (fun t => ‖D n (g t)‖^2) (volume.restrict (U.slab i)) := (hG n).mono_measure hμ
    have hb : Integrable (fun t => A n*‖V n (f t)‖^2) (volume.restrict (U.slab i)) := ((hF n).mono_measure hμ).const_mul (A n)
    calc
      _ = (∫ t in U.slab i,‖D n (g t)‖^2)+(∫ t in U.slab i,A n*‖V n (f t)‖^2) := by
        rw [integral_const_mul]
        rfl
      _ = _ := (integral_add ha hb).symm
  simp_rw [eqf]
  exact K.sum_integral_subordinate_internal I parent ht φ hφ

theorem planeNVBSearchCell_truncatedPrice_retile_internal :
    let n := fun s l => (S s).val.leafNodes.get l
    let active := fun i (z : PlaneNVBNode r) => PlaneNVBTree.isInternalAt ((M i).val.refinement z.root) z.path
    (∑ s,(planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s (S s) : ℝ))=
      ∑ i,∑ l : Fin (S (parent i)).val.leafNodes.length,if active i (n (parent i) l) then
        (planeNVBSearchCellPriceInternal I M j p x hx f I i (n (parent i) l) : ℝ) else 0 := by
  intro n active
  let E := fun i z => (planeNVBSearchCellPriceInternal I M j p x hx f I i z : ℝ)
  let F := fun s i => ∑ l : Fin (S s).val.leafNodes.length,
    if I.slab i⊆K.slab s ∧ active i (n s l) then E i (n s l) else 0
  have hs (s) : (planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s (S s) : ℝ)=∑ i,F s i := by
    unfold planeNVBSearchCellTruncatedForestPriceInternal planeNVBSearchCellTruncatedPriceInternal
    simp only [NNReal.coe_sum,apply_ite (fun z : NNReal => (z : ℝ)),NNReal.coe_zero]
    exact Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have notmem (s) (hs : s≠parent i) : ¬I.slab i⊆K.slab s := by
    intro h
    obtain ⟨t,hi⟩ := I.slab_nonempty i
    exact (K.slabs_disjoint s (parent i) hs).le_bot ⟨h hi,ht i hi⟩
  rw [Finset.sum_eq_single (parent i) (fun s _ hs => by simp [F,notmem s hs]) (by simp)]
  simp only [F,ht i,true_and,E]

end SpaceTimeOptimality.Optimality
