module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchGlobalComparisonInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellSubadditiveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPricedComparisonMassInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAllConformingTargetsReachableV2Internal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCommonTimeComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatComparisonTimePartitionIntegralInternal

/-! Constant-one comparison of common-cut overlay forest prices with the
actual competitor prices. The selected fine solution remains fixed while
independent competitor time slabs regroup the physical integrals. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

section

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (F : TimePartition T) (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hxF : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))

private theorem forestPrice_antitone (K : TimePartition T) (i : Fin K.slabCount)
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (href : Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep M N) :
    planeNVBSearchCellForestPriceInternal F MF j p x hxF f K i N ≤
      planeNVBSearchCellForestPriceInternal F MF j p x hxF f K i M := by
  let w := planeNVBSearchCellPriceInternal F MF j p x hxF f K i
  have hsub (z) : w (z.child false) + w (z.child true) ≤ w z :=
    planeNVBSearchCellPrice_children_le_internal F MF j p x hxF f K i z
  have hhistory := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal M N).mp href
  have hsum := PlaneNVBRawForestMeshV2.pricedComparisonMass_sum_eq_of_internal_subset_internal
    M.val N.val w hhistory
  change (∑ l : Fin N.val.leafNodes.length, w (N.val.leafNodes.get l)) ≤
    ∑ l : Fin M.val.leafNodes.length, w (M.val.leafNodes.get l)
  rw [← hsum]
  exact Finset.sum_le_sum fun l _ =>
    N.val.pricedComparisonMass_le_internal w hsub (M.val.leafNodes.get l)

private theorem forestPrice_retile (K Q : TimePartition T)
    (S : Fin K.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (parent : Fin Q.slabCount → Fin K.slabCount)
    (ht : ∀ q, Q.slab q ⊆ K.slab (parent q)) :
    (∑ s, (planeNVBSearchCellForestPriceInternal F MF j p x hxF f K s (S s) : ℝ)) =
      ∑ q, (planeNVBSearchCellForestPriceInternal F MF j p x hxF f Q q (S (parent q)) : ℝ) := by
  let g := planeNVBSearchCellFineGradientInternal F MF j p x hxF f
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
      (planeNVBSearchCellForestPriceInternal F MF j p x hxF f U i (S s) : ℝ)=∫ t in U.slab i,φ s t := by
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
  exact K.sum_integral_subordinate_internal Q parent ht φ hφ

end

/-- Every common-cut forest that refines its contained competitor meshes has
no larger total fine-field price than those actual competitor meshes. -/
theorem planeNVBSearchCommonCutPrice_le_competitor_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (F : TimePartition T) (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (Q : TimePartition T) (MQ : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hxF : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let A := TimePartition.commonCutPartitionInternal Q F
    ∀ (S : Fin A.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a),
      (∀ (i : Fin A.slabCount) (q : Fin Q.slabCount), Q.slab q ⊆ A.slab i →
        Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (MQ q) (S i)) →
      (∑ i : Fin A.slabCount,
        (planeNVBSearchCellForestPriceInternal F MF j p x hxF f A i (S i) : ℝ)) ≤
        ∑ q : Fin Q.slabCount,
          (planeNVBSearchCellForestPriceInternal F MF j p x hxF f Q q (MQ q) : ℝ) := by
  classical
  intro A S hS
  have covers (q : Fin Q.slabCount) : ∃ i : Fin A.slabCount, Q.slab q ⊆ A.slab i :=
    A.exists_slab_container_of_cuts_internal Q
      (TimePartition.commonCutPartitionInternal_cuts_subset_left Q F) q
  choose parent hparent using covers
  rw [forestPrice_retile F MF j p x hxF f A Q S parent hparent]
  apply Finset.sum_le_sum
  intro q _
  exact_mod_cast forestPrice_antitone F MF j p x hxF f Q q
    (MQ q) (S (parent q)) (hS (parent q) q (hparent q))

/-- The same forest price is bounded by the two selected gradients and the
actual competitor spatial indicators, with constant one. -/
theorem planeNVBSearchCommonCutPrice_le_spatialIndicator_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (F : TimePartition T) (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (Q : TimePartition T) (MQ : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hxF : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
    (hxQ : x∈planeNVBConformingFESpace p (MQ ⟨0,Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let A := TimePartition.commonCutPartitionInternal Q F
    let gF := planeNVBSearchCellFineGradientInternal F MF j p x hxF f
    let gQ := planeNVBSearchCellFineGradientInternal Q MQ j p x hxQ f
    ∀ (S : Fin A.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a),
      (∀ (i : Fin A.slabCount) (q : Fin Q.slabCount), Q.slab q ⊆ A.slab i →
        Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (MQ q) (S i)) →
      (∑ i : Fin A.slabCount,
        (planeNVBSearchCellForestPriceInternal F MF j p x hxF f A i (S i) : ℝ)) ≤
        ‖gF-gQ‖^2 +
        ∑ q : Fin Q.slabCount, ∑ l : Fin (MQ q).val.leafNodes.length,
          (planeNVBSpatialIndicatorSqInternal Q MQ j p x hxQ f q l : ℝ) := by
  intro A gF gQ S hS
  exact (planeNVBSearchCommonCutPrice_le_competitor_internal F MF Q MQ j p x hxF f S hS).trans
    (planeNVBSearchGlobalPrice_le_spatialIndicator_internal F MF Q MQ j p x hxF hxQ f)

end SpaceTimeOptimality.Optimality
