module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauOrdinaryTestInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauTestPolynomialStageEquivInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCoefficientsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialCoeffEvalLinear
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictLp

/-! Construction of the ordinary space-time test from the spatial operators
at the projected Radau nodes in the Radau companion paper, Lemma 3.1. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

/-- Extract the coefficients of the actual slabwise time projection as a linear map. -/
noncomputable def TimePartition.projectedSlabCoefficients (I : TimePartition T)
    (i : Fin I.slabCount) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Lp E 2 (volume.restrict (Ioo 0 T.val)) →ₗ[ℝ] (Fin (m+1) → E) := by
  let a := I.cut i.castSucc
  let b := I.cut i.succ
  let h := I.cut_strictMono i.castSucc_lt_succ
  let R := planeNVBSearchCellRestrictLpInternal (heatTimeSlabMeasure_le_global_internal T I i) E
  let c v := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal m a b h (R v)).choose
  let A := heatHilbertSlabPolynomialCoeffEvalLinear_internal (E:=E) m a b
  let B := (heatHilbertSlabPolynomialProjection_internal m a b h).comp R
  have hc v : A (c v) = B v :=
    (heatHilbertSlabPolynomial_coefficients_eq_projection_iff_internal m a b h _ _).2
      (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal m a b h (R v)).choose_spec.1
  have inj : Function.Injective A := heatHilbertSlabPolynomialEvalLp_injective_internal m a b h
  exact { toFun := c
          map_add' := fun u v => inj (by rw [hc,map_add,map_add,hc,hc])
          map_smul' := fun s v => inj (by rw [hc,map_smul,map_smul,hc]; rfl) }

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "V" => SpatialH10 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω
local notation "E" => Lp V 2 (volume.restrict (Ioo 0 T.val))

namespace PlaneNVBSpaceTimeMeshV2

/-- The ordinary test space and its legal nodal values are linearly equivalent. -/
noncomputable def ordinaryRadauStageEquiv
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) :
    Q.radauOrdinaryTestSpaceInternal p k ≃ₗ[ℝ]
      ((i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → Q.localRadauStageSpaceInternal p k i l) := by
  let e := Q.radauOrdinaryFamilyEquivInternal p k
  have hae (v : Q.radauOrdinaryTestSpaceInternal p k) (i) :
      ⇑v.val =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t (e v i).val :=
    (Q.radauOrdinary_polynomial_existsUnique_internal p k v i).choose_spec.1
  refine (e.toLinearEquiv ⟨?_,?_⟩).trans (Q.radauTestPolynomialStageEquivInternal p k)
  · intro v u
    funext i
    exact ((Q.radauOrdinary_polynomial_existsUnique_internal p k (v+u) i).choose_spec.2
      (e v i + e u i) (by
        filter_upwards [ae_mono (Q.time.radauAdjoint_slab_measure_le_global_internal i)
          (Lp.coeFn_add v.val u.val),hae v i,hae u i] with t h hv hu
        exact h.trans ((congrArg₂ (·+·) hv hu).trans (map_add _ _ _).symm))).symm
  · intro c v
    funext i
    exact ((Q.radauOrdinary_polynomial_existsUnique_internal p k (c • v) i).choose_spec.2
      (c • e v i) (by
        filter_upwards [ae_mono (Q.time.radauAdjoint_slab_measure_le_global_internal i)
          (Lp.coeFn_smul c v.val),hae v i] with t h hv
        exact h.trans ((congrArg (c • ·) hv).trans (map_smul _ _ _).symm))).symm

/-- Assemble any family of linear spatial maps into one ordinary Radau test
after the orthogonal time projection. The last slot has the reduced FE carrier. -/
noncomputable def spatialRadauInterpolant
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (A : (i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → V →ₗ[ℝ] Q.localRadauStageSpaceInternal p k i l) :
    E →ₗ[ℝ] Q.radauOrdinaryTestSpaceInternal p k := by
  let m := k.val-2+1
  let c i := Q.time.projectedSlabCoefficients i m V
  let node i l := Q.time.rightRadauNode i (k.val-2) l
  let eval (i) (l) (v : E) := PolynomialModule.eval (node i l) (heatTemporalPolynomial_ofCoeffs m (c i v))
  let values : E →ₗ[ℝ] ((i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → Q.localRadauStageSpaceInternal p k i l) := {
    toFun := fun v i l => A i l (eval i l v)
    map_add' := by
      intro v w
      funext i l
      simp only [eval,heatTemporalPolynomial_ofCoeffs_eval,map_add,Pi.add_apply,smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro s v
      funext i l
      simp only [eval,heatTemporalPolynomial_ofCoeffs_eval,map_smul,Pi.smul_apply,RingHom.id_apply]
      rw [← map_smul,Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => smul_comm .. }
  exact (Q.ordinaryRadauStageEquiv p k).symm.toLinearMap.comp values

/-- The assembled ordinary polynomial takes exactly its specified projected
nodal value, including the outgoing slot. -/
theorem spatialRadauInterpolant_stage
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (A : (i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → V →ₗ[ℝ] Q.localRadauStageSpaceInternal p k i l)
    (v : E) (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
    let t := Q.time.rightRadauNode i (k.val-2) l
    let c := Q.time.projectedSlabCoefficients i (k.val-2+1) V v
    PolynomialModule.eval t (Q.radauOrdinaryFamilyEquivInternal p k (Q.spatialRadauInterpolant p k A v) i).val =
      (A i l (PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs (k.val-2+1) c))).val := by
  let vals := fun i l => A i l (PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l)
    (heatTemporalPolynomial_ofCoeffs (k.val-2+1) (Q.time.projectedSlabCoefficients i (k.val-2+1) V v)))
  exact congrArg (fun g => (g i l).val) ((Q.ordinaryRadauStageEquiv p k).apply_symm_apply vals)

end PlaneNVBSpaceTimeMeshV2
end SpaceTimeOptimality.Optimality
