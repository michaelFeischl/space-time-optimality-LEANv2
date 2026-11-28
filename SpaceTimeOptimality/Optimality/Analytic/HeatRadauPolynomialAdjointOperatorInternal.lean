module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalLinearityInternal

/-! The polynomial adjoint as a bounded linear operator between the two
actual time-polynomial Hilbert subspaces of a physical slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- With L² norms on both polynomial subspaces, R⋆ is a continuous linear
operator with a k-only norm bound. Its action on every coefficient vector
is exactly the previously constructed projected test. -/
theorem TimePartition.radauPolynomialAdjoint_operator_internal :
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let hab := P.cut_strictMono i.castSucc_lt_succ
    let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=E) (j+1) a b hab
    let W := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=E) (j+2) a b hab
    ∃ A : S →L[ℝ] W, ‖A‖ ≤ heatRadauAdjointOperatorBoundInternal j ∧
      ∀ c : Fin ((j+1)+1) → E,
        (A ⟨heatHilbertSlabPolynomialEvalLp_internal (j+1) a b c,⟨c,rfl⟩⟩).val =
          P.radauPolynomialAdjointInternal i j (heatTemporalPolynomial_ofCoeffs (j+1) c) := by
  intro a b hab S W
  let R := P.radauAdjointLinearInternal (E:=E) i j
  let V := Lp E 2 (volume.restrict (Ioo a b))
  let D : PolynomialModule ℝ E →ₗ[ℝ] V := {
    toFun := fun p => (P.radauAdjointLocal_open_memLp_internal i j p).toLp _
    map_add' p q := by
      rw [← MemLp.toLp_add (P.radauAdjointLocal_open_memLp_internal i j p) (P.radauAdjointLocal_open_memLp_internal i j q)]
      exact (MemLp.toLp_eq_toLp_iff ..).mpr (Filter.Eventually.of_forall (fun t => congrFun (R.map_add p q) t))
    map_smul' r p := by
      change _ = r • (P.radauAdjointLocal_open_memLp_internal i j p).toLp _
      rw [← MemLp.toLp_const_smul r (P.radauAdjointLocal_open_memLp_internal i j p)]
      exact (MemLp.toLp_eq_toLp_iff ..).mpr (Filter.Eventually.of_forall (fun t => congrFun (R.map_smul r p) t)) }
  let C : (Fin ((j+1)+1) → E) →ₗ[ℝ] PolynomialModule ℝ E := {
    toFun := heatTemporalPolynomial_ofCoeffs (j+1)
    map_add' c d := by
      apply PolynomialModule.ext
      ext n
      change _ = (heatTemporalPolynomial_ofCoeffs (j+1) c).coeff n + (heatTemporalPolynomial_ofCoeffs (j+1) d).coeff n
      simp only [heatTemporalPolynomial_ofCoeffs_coeff]
      split <;> simp
    map_smul' r c := by
      apply PolynomialModule.ext
      ext n
      change _ = r • (heatTemporalPolynomial_ofCoeffs (j+1) c).coeff n
      simp only [heatTemporalPolynomial_ofCoeffs_coeff]
      split <;> simp }
  let L := heatHilbertSlabPolynomialCoeffEvalLinear_internal (E:=E) (j+1) a b
  let e : (Fin ((j+1)+1) → E) ≃ₗ[ℝ] S := LinearEquiv.ofInjective L
    (heatHilbertSlabPolynomialEvalLp_injective_internal (j+1) a b hab)
  let F : S →ₗ[ℝ] W := (W.orthogonalProjectionOnto.toLinearMap.comp D).comp (C.comp e.symm.toLinearMap)
  have act (c) : (F (e c)).val=P.radauPolynomialAdjointInternal i j (C c) := by
    change W.starProjection (D (C (e.symm (e c)))) = _
    rw [e.symm_apply_apply]
    rfl
  have hF (x : S) : ‖F x‖≤heatRadauAdjointOperatorBoundInternal j*‖x‖ := by
    obtain ⟨c,rfl⟩ := e.surjective x
    change ‖(F (e c)).val‖ ≤ _
    rw [act]
    apply P.radauPolynomialAdjoint_norm_le_internal
    intro n hn
    change (heatTemporalPolynomial_ofCoeffs (j+1) c).coeff n=0
    simp only [heatTemporalPolynomial_ofCoeffs_coeff,dif_neg (by omega : ¬n<(j+1)+1)]
  exact ⟨F.mkContinuous _ hF,F.mkContinuous_norm_le (heatRadauAdjointOperatorBoundInternal_pos _).le hF,act⟩

end SpaceTimeOptimality.Optimality
