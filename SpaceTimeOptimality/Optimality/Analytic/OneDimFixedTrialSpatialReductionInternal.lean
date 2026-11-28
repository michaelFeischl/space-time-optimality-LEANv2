module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRefinedPrismEnergyBoundInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeightedPhysicalSlabsInternal

/-! Fixed-function spatial reduction over the physical descendants of an
interval prism, with both spatial length scales and all interior faces. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- Actual fine cells on a single fine slab that lie inside the old spatial
cell, each carrying its own full squared spatial indicator. -/
@[expose] noncomputable def oneDimRadauDescendantSlabSpatialSqInternal
    (U : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k)
    (j : Fin U.time.slabCount) (T : SpatialInterval)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) : ℝ :=
  ∑ J : oneDimCellDescendantsInternal (U.spatial j) T,
    (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd U p k v j
      ⟨J.val,((mem_oneDimCellDescendantsInternal _ _ _).mp J.property).1⟩ f).val

/-- All actual fine slabs contained in an old slab. -/
@[expose] noncomputable def TimePartition.descendantSlabsInternal (U P : TimePartition tEnd)
    (i : Fin P.slabCount) : Finset (Fin U.slabCount) := by
  classical
  exact Finset.univ.filter fun j => U.slab j ⊆ P.slab i

theorem TimePartition.mem_descendantSlabsInternal (U P : TimePartition tEnd) (i : Fin P.slabCount)
    (j : Fin U.slabCount) : j ∈ U.descendantSlabsInternal P i ↔ U.slab j ⊆ P.slab i := by
  classical
  simp [descendantSlabsInternal]

variable {P U : OneDimSpaceTimeMesh domain roots tEnd}

/-- Sum the squared spatial indicators of a fixed trial on every actual
descendant of one old prism. For a common diameter factor r ≤ 1, the
volume part gains r² and the face part r, yielding the stated bound. -/
theorem oneDimRadauSpatialIndicatorSq_descendants_le_of_sizes_internal
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U) (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) (he : v.val.val = u.val.val)
    (i : Fin P.time.slabCount) (T : {c : SpatialInterval // c ∈ (P.spatial i).cells})
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsize : ∀ (j : Fin U.time.slabCount), U.time.slab j ⊆ P.time.slab i →
      ∀ J : {c : SpatialInterval // c ∈ (U.spatial j).cells}, J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell →
        let h := T.val.right-T.val.left
        let C := (P.reducedCellInternal i T).val
        J.val.right-J.val.left ≤ r*h ∧
          (U.reducedCellInternal j J).val.right-(U.reducedCellInternal j J).val.left ≤
            r*(if U.time.cut j.succ = P.time.cut i.succ then C.right-C.left else h)) :
    (∑ j : U.time.descendantSlabsInternal P.time i,
      oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val T.val f) ≤
      r*(oneDimRadauSpatialIndicatorSqInternal domain roots tEnd P p k u i T f).val := by
  classical
  let S := U.time.descendantSlabsInternal P.time i
  let h := T.val.right-T.val.left
  let C := (P.reducedCellInternal i T).val
  let H := C.right-C.left
  have hpos : 0 ≤ h := sub_nonneg.mpr T.val.left_lt_right.le
  have hh : h ≤ H := P.length_le_reducedCellInternal i T
  let w (j : S) := if U.time.cut j.val.succ = P.time.cut i.succ then H else h
  have hw (j : S) : 0 ≤ w j := by dsimp only [w]; split <;> first | exact hpos.trans hh | exact hpos
  have hwH (j : S) : w j ≤ H := by dsimp only [w]; split <;> first | rfl | exact hh
  have hI (j : S) := (U.time.mem_descendantSlabsInternal P.time i j.val).mp j.property
  let ends := fun j : S => (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.val.castSucc_lt_succ)).mp (hI j)
  let g := oneDimRadauPrismResidualInternal domain roots tEnd P p k u i T f
  let X := (P.spatial i).cellInteriorFaceCoordinates T
  let F := fun x : X => oneDimRadauCellFaceFieldInternal P p k u i T x
  let W (j : S) := U.time.weightedEndpointEnergyInternal j.val k.val ((r*h)^2) ((r*w j)^2)
    (heatIocL2RestrictionInternal (ends j).2 (ends j).1 g)
  let J (j : S) (x : X) := U.time.weightedEndpointEnergyInternal j.val k.val (r*h) (r*w j)
    (heatIocL2RestrictionInternal (ends j).2 (ends j).1 (F x))
  let V := P.time.weightedEndpointEnergyInternal i k.val (h^2) (H^2) g
  let G := fun x : X => P.time.weightedEndpointEnergyInternal i k.val h H (F x)
  have hlocal (j : S) : oneDimRadauDescendantSlabSpatialSqInternal U p k v j.val T.val f ≤
      W j + ∑ x : X, J j x :=
    oneDimRadauSpatialIndicatorSq_descendant_slab_le_internal p k href u v he i j.val (hI j) T f
      (r*h) (r*w j) (mul_nonneg hr hpos) (mul_nonneg hr (hw j)) (hsize j.val (hI j))
  have hvol : (∑ j : S, W j) ≤ r^2*V := by
    apply P.time.weightedEndpointEnergy_descendant_slabs_le_internal U.time i S hI k.val
      (fun _ => (r*h)^2) (fun j => (r*w j)^2) (h^2) (H^2) (r^2) (sq_nonneg _)
      (pow_le_pow_left₀ hpos hh 2) (sq_nonneg _)
    · intro j; rw [mul_pow]
    · intro j; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw j) (hwH j) 2) (sq_nonneg _)
    · intro j hj; simp only [w,ite_eq_right hj,mul_pow,le_refl]
  have hface (x : X) : (∑ j : S, J j x) ≤ r*G x := by
    apply P.time.weightedEndpointEnergy_descendant_slabs_le_internal U.time i S hI k.val
      (fun _ => r*h) (fun j => r*w j) h H r hpos hh hr
    · exact fun _ => le_rfl
    · exact fun j => mul_le_mul_of_nonneg_left (hwH j) hr
    · intro j hj; simp only [w,ite_eq_right hj,le_refl]
  have hV : 0 ≤ V := by
    simpa only [TimePartition.weightedEndpointEnergyInternal,zero_mul,sub_self,add_zero,V] using
      P.time.weightedEndpointEnergy_mono_internal i k.val g (sq_nonneg h) (sq_nonneg H)
  have hparent : (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd P p k u i T f).val = V + ∑ x : X, G x :=
    oneDimRadauSpatialIndicatorSq_eq_weighted_internal P p k u i T f
  calc
    _ ≤ ∑ j : S, (W j + ∑ x : X, J j x) := Finset.sum_le_sum fun j _ => hlocal j
    _ = (∑ j : S, W j) + ∑ x : X, ∑ j : S, J j x := by rw [Finset.sum_add_distrib,Finset.sum_comm (f := J)]
    _ ≤ r^2*V + ∑ x : X, r*G x := add_le_add hvol (Finset.sum_le_sum fun x _ => hface x)
    _ ≤ r*(oneDimRadauSpatialIndicatorSqInternal domain roots tEnd P p k u i T f).val := by
      rw [hparent,mul_add,Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith : r^2 ≤ r) hV) le_rfl

end SpaceTimeOptimality.Optimality
