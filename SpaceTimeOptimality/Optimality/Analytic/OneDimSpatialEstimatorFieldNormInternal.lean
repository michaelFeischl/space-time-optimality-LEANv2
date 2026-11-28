module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRefinedFaceEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedSpatialRefinementInternal
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! The physical spatial estimator is a Hilbert product norm. This yields
the reverse triangle inequality for two trials on any fixed fine patch. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {tEnd : {t : ℝ // 0 < t}} {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}

/-- Two weighted fields representing the raw and endpoint-complement terms
of the squared estimator. -/
@[expose] noncomputable def TimePartition.weightedEndpointFieldInternal
    (P : TimePartition tEnd) (i : Fin P.slabCount) (k : ℕ)
    (a b : ℝ) {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (g : Lp Z 2 (volume.restrict (P.slab i))) :
    WithLp 2 (Lp Z 2 (volume.restrict (P.slab i)) × Lp Z 2 (volume.restrict (P.slab i))) :=
  WithLp.toLp 2 (Real.sqrt a • g, Real.sqrt (b-a) • P.endpointComplementProjection i k Z g)

theorem TimePartition.weightedEndpointField_norm_sq_internal
    (P : TimePartition tEnd) (i : Fin P.slabCount) (k : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (g : Lp Z 2 (volume.restrict (P.slab i))) :
    ‖P.weightedEndpointFieldInternal i k a b g‖^2 = P.weightedEndpointEnergyInternal i k a b g := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt a • g‖^2 + ‖Real.sqrt (b-a) • P.endpointComplementProjection i k Z g‖^2 = _
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt ha,Real.sq_sqrt (sub_nonneg.mpr hab),TimePartition.weightedEndpointEnergyInternal]

/-- The weighted residual and weighted face fields on one actual prism. -/
@[expose] noncomputable def oneDimRadauSpatialEstimatorFieldInternal
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (i : Fin Q.time.slabCount) (T : {v : SpatialInterval // v ∈ (Q.spatial i).cells})
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    let L := Lp (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)) 2 (volume.restrict (Q.time.slab i))
    let J := Lp ℝ 2 (volume.restrict (Q.time.slab i))
    let F := (Q.spatial i).cellInteriorFaceCoordinates T
    WithLp 2 (WithLp 2 (L × L) × PiLp 2 (fun _ : F => WithLp 2 (J × J))) :=
  let h := T.val.right-T.val.left
  let C := (Q.reducedCellInternal i T).val
  let H := C.right-C.left
  let r := oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T f
  let j := oneDimRadauCellFaceFieldInternal Q p k u i T
  WithLp.toLp 2 (Q.time.weightedEndpointFieldInternal i k.val (h^2) (H^2) r,
    WithLp.toLp 2 (fun x => Q.time.weightedEndpointFieldInternal i k.val h H (j x)))

/-- Exact norm of the selected physical fields. -/
theorem oneDimRadauSpatialEstimatorField_norm_sq_internal
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (i : Fin Q.time.slabCount) (T : {v : SpatialInterval // v ∈ (Q.spatial i).cells})
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    ‖oneDimRadauSpatialEstimatorFieldInternal Q p k u i T f‖^2 =
      (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k u i T f).val := by
  let h := T.val.right-T.val.left
  let C := (Q.reducedCellInternal i T).val
  let H := C.right-C.left
  let r := oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T f
  let jf := oneDimRadauCellFaceFieldInternal Q p k u i T
  have h0 : 0 ≤ h := sub_nonneg.mpr T.val.left_lt_right.le
  have hle : h ≤ H := Q.length_le_reducedCellInternal i T
  rw [WithLp.prod_norm_sq_eq_of_L2,oneDimRadauSpatialIndicatorSq_eq_weighted_internal]
  change ‖Q.time.weightedEndpointFieldInternal i k.val (h^2) (H^2) r‖^2 +
    ‖(WithLp.toLp 2 (fun x => Q.time.weightedEndpointFieldInternal i k.val h H (jf x)) :
      PiLp 2 (fun _ : (Q.spatial i).cellInteriorFaceCoordinates T => _))‖^2 = _
  rw [Q.time.weightedEndpointField_norm_sq_internal i k.val (sq_nonneg h) (pow_le_pow_left₀ h0 hle 2),
    PiLp.norm_sq_eq_of_L2]
  apply congrArg (Q.time.weightedEndpointEnergyInternal i k.val (h^2) (H^2) r + ·)
  exact Finset.sum_congr rfl (fun x _ => Q.time.weightedEndpointField_norm_sq_internal i k.val h0 hle (jf x))

private theorem patch_field_reverse_triangle {ι : Type*} [Fintype ι] {Z : ι → Type*}
    [∀ i, NormedAddCommGroup (Z i)] (x y : (i : ι) → Z i) (a b : ι → ℝ)
    (hx : ∀ i, ‖x i‖^2 = a i) (hy : ∀ i, ‖y i‖^2 = b i) :
    |Real.sqrt (∑ i, a i) - Real.sqrt (∑ i, b i)| ≤ Real.sqrt (∑ i, ‖x i - y i‖^2) := by
  let X : PiLp 2 Z := WithLp.toLp 2 x
  let Y : PiLp 2 Z := WithLp.toLp 2 y
  have norm_eq (V : PiLp 2 Z) (f : ι → ℝ) (hf : ∀ i, ‖V i‖^2 = f i) :
      Real.sqrt (∑ i, f i) = ‖V‖ := by
    have h := (PiLp.norm_sq_eq_of_L2 Z V).trans (Finset.sum_congr rfl (fun i _ => hf i))
    exact (congrArg Real.sqrt h.symm).trans (Real.sqrt_sq (norm_nonneg _))
  calc
    _ = |‖X‖-‖Y‖| := congrArg₂ (fun v w : ℝ => |v-w|) (norm_eq X a hx) (norm_eq Y b hy)
    _ ≤ ‖X-Y‖ := abs_norm_sub_norm_le X Y
    _ = _ := (norm_eq (X-Y) _ (fun _ => rfl)).symm

/-- The difference of the two spatial indicators on a fixed patch is bounded
by the L² product norm of the physical changes in its weighted fields. -/
theorem oneDimRadauSpatialIndicator_patch_reverse_triangle_internal
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (M : Finset Q.PrismTag) :
    let I := fun t : M => t.val.1
    let T := fun t : M => Q.cellAtPrismTagInternal t.val
    let η := fun w t => (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k w (I t) (T t) f).val
    let F := fun w t => oneDimRadauSpatialEstimatorFieldInternal Q p k w (I t) (T t) f
    |Real.sqrt (∑ t : M, η v t) - Real.sqrt (∑ t : M, η u t)| ≤
      Real.sqrt (∑ t : M, ‖F v t - F u t‖^2) := by
  classical
  intro I T η F
  exact patch_field_reverse_triangle (F v) (F u) (η v) (η u)
    (fun t => oneDimRadauSpatialEstimatorField_norm_sq_internal Q p k v (I t) (T t) f)
    (fun t => oneDimRadauSpatialEstimatorField_norm_sq_internal Q p k u (I t) (T t) f)

end SpaceTimeOptimality.Optimality
