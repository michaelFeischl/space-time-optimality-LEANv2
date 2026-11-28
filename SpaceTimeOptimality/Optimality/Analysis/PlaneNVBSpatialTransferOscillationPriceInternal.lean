module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal

/-! The original load's core-cell oscillation is contained in the actual
full spatial search price, with coefficient one. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- The same physical cell restriction underlies the residual estimate and
search price; their independently constructed L² maps agree. -/
theorem PlaneNVBMeshV2.cellL2Restriction_eq_search_internal
    (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : PlaneNVBNode r)
    (hn : n∈S.val.leafNodes) (h : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
    S.cellL2RestrictionInternal n hn h =
      planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ h := by
  apply Lp.ext
  exact (S.cellL2Restriction_ae_internal n hn h).trans
    (planeNVBSearchCellRestrictLp_ae_internal (a.searchCellMeasure_le_domain_internal n) h).symm

/-- Every core-cell original-load oscillation is square integrable, and
its exact physical area-weighted sum is bounded by the full search price.
No relation between the fine solver partition and candidate slab is needed. -/
theorem planeNVBSpatialTransfer_oscillationPrice_internal :
    let O (l : Fin S.val.leafNodes.length) (t : ℝ) :=
      S.cellL2RestrictionInternal (S.val.leafNodes.get l) (List.get_mem _ l) (f t) -
        (a.nodeTriangle (S.val.leafNodes.get l)).searchValueProjectorInternal p.val
          (S.cellL2RestrictionInternal (S.val.leafNodes.get l) (List.get_mem _ l) (f t))
    (∀ l : Fin S.val.leafNodes.length, IntegrableOn (fun t => ‖O l t‖^2) (K.slab s)) ∧
      (∑ l : Fin S.val.leafNodes.length,
        volume.real (a.nodeTriangle (S.val.leafNodes.get l)).triangle.closedInterior *
          ∫ t in K.slab s, ‖O l t‖^2) ≤
        (planeNVBSearchCellForestPriceInternal I M j p x hx f K s S : ℝ) := by
  intro O
  constructor
  · intro l
    let Z := planeNVBProjectedCellOscillationTimeInternal K S p f s l
    have hZ : Integrable (fun t => ‖Z t‖^2) (volume.restrict (K.slab s)) :=
      (Lp.memLp Z).integrable_norm_pow (by decide)
    have he := planeNVBProjectedCellOscillationTime_ae_internal K S p f s l
    change (Z : ℝ → _) =ᵐ[volume.restrict (K.slab s)] O l at he
    exact hZ.congr (he.mono fun t ht => congrArg (fun z => ‖z‖^2) ht)
  · unfold planeNVBSearchCellForestPriceInternal
    rw [NNReal.coe_sum]
    apply Finset.sum_le_sum
    intro l _
    let n := S.val.leafNodes.get l
    let B := a.nodeTriangle n
    let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
    have he (t : ℝ) : O l t=R (f t)-B.searchValueProjectorInternal p.val (R (f t)) := by
      change S.cellL2RestrictionInternal n (List.get_mem _ l) (f t) -
        B.searchValueProjectorInternal p.val (S.cellL2RestrictionInternal n (List.get_mem _ l) (f t)) = _
      rw [S.cellL2Restriction_eq_search_internal n (List.get_mem _ l)]
    have hgrad : 0≤∫ t in K.slab s,
        ‖planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
            (planeNVBSearchCellFineGradientInternal I M j p x hx f t) -
          B.searchGradientProjectorInternal p.val
            (planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
              (planeNVBSearchCellFineGradientInternal I M j p x hx f t))‖^2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [planeNVBSearchCellPrice_eq_internal I M j p x hx f K s n]
    simp_rw [he]
    exact le_add_of_nonneg_left hgrad

end SpaceTimeOptimality.Optimality
