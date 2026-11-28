module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Stable oblique Galerkin projections for square finite-dimensional
trial and test pairs of a bounded real bilinear form. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def restrictTests (B : U →L[ℝ] (V →L[ℝ] ℝ)) (Y : Submodule ℝ V) :
    U →L[ℝ] (Y →L[ℝ] ℝ) :=
  (((ContinuousLinearMap.compL ℝ Y V ℝ).flip Y.subtypeL).comp B)

variable (B : U →L[ℝ] (V →L[ℝ] ℝ)) (X : Submodule ℝ U) (Y : Submodule ℝ V)
    (α : ℝ) (hα : 0<α)
    (hinf : ∀ z : X, α*‖z‖ ≤ ‖(B z.val).comp Y.subtypeL‖)

include hα hinf in
private theorem restricted_injective : Function.Injective ((restrictTests B Y).comp X.subtypeL) := by
  let R := (restrictTests B Y).comp X.subtypeL
  intro x y hxy
  have h : α*‖x-y‖ ≤ ‖R (x-y)‖ := hinf (x-y)
  change R x=R y at hxy
  rw [map_sub,hxy,sub_self,ContinuousLinearMap.opNorm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp ((nonpos_of_mul_nonpos_right h hα).antisymm (norm_nonneg _)))

variable [hXfinite : FiniteDimensional ℝ X] [hYfinite : FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ Y)

include hXfinite hYfinite hα hinf hdim in
/-- Existence and uniqueness of the bounded Galerkin map. Each output lies
in the trial subspace and has the same bilinear moments on the test subspace. -/
theorem heatBilinearGalerkinProjection_existsUnique_internal :
    ∃! P : U →L[ℝ] U, ∀ x : U, P x ∈ X ∧ ∀ y : Y, B (P x) y.val = B x y.val := by
  let G := restrictTests B Y
  let R := G.comp X.subtypeL
  let D : (Y →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Y →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have hd : Module.finrank ℝ X = Module.finrank ℝ (Y →L[ℝ] ℝ) :=
    (hdim.trans (Subspace.dual_finrank_eq (K := ℝ) (V := Y)).symm).trans D.finrank_eq
  have hinj : Function.Injective R := restricted_injective B X Y α hα hinf
  have hsurj : Function.Surjective R := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := R.toLinearMap)).mp hinj
  let e := LinearEquiv.ofBijective R.toLinearMap ⟨hinj,hsurj⟩
  let L := (LinearMap.toContinuousLinearMap e.symm.toLinearMap).comp G
  let P := X.subtypeL.comp L
  have hR (x : U) : R (L x) = G x := e.apply_symm_apply (G x)
  have hp (x : U) : P x ∈ X ∧ ∀ y : Y, B (P x) y.val = B x y.val :=
    ⟨(L x).property,fun y => congrArg (fun l : Y →L[ℝ] ℝ => l y) (hR x)⟩
  refine ⟨P,hp,?_⟩
  intro Q hQ
  apply ContinuousLinearMap.ext
  intro x
  let z : X := ⟨Q x,(hQ x).1⟩
  have hz : R z = G x := ContinuousLinearMap.ext (fun y => (hQ x).2 y)
  exact congrArg Subtype.val (hinj (hz.trans (hR x).symm))

/-- The unique projection associated to the given finite-dimensional Petrov--Galerkin pair. -/
noncomputable def heatBilinearGalerkinProjectionInternal : U →L[ℝ] U :=
  (heatBilinearGalerkinProjection_existsUnique_internal B X Y α hα hinf hdim).choose

/-- Norm bound, range, moment equations, fixed points and idempotence of the
canonical projection. The constant also covers the zero-dimensional case. -/
theorem heatBilinearGalerkinProjection_properties_internal :
    let P := heatBilinearGalerkinProjectionInternal B X Y α hα hinf hdim
    ‖P‖ ≤ ‖B‖/α ∧
      (∀ x, P x ∈ X ∧ ∀ y : Y, B (P x) y.val = B x y.val) ∧
      (∀ x ∈ X, P x=x) ∧ P.comp P=P := by
  intro P
  have hp := (heatBilinearGalerkinProjection_existsUnique_internal B X Y α hα hinf hdim).choose_spec.1
  have htest (x : U) : (B (P x)).comp Y.subtypeL = (B x).comp Y.subtypeL :=
    ContinuousLinearMap.ext (fun y => (hp x).2 y)
  have hfix (x : U) (hx : x∈X) : P x=x :=
    congrArg Subtype.val (restricted_injective B X Y α hα hinf
      (a₁ := (⟨P x,(hp x).1⟩ : X)) (a₂ := (⟨x,hx⟩ : X)) (htest x))
  refine ⟨P.opNorm_le_bound (div_nonneg B.opNorm_nonneg hα.le) ?_,hp,hfix,
    ContinuousLinearMap.ext (fun x => hfix (P x) (hp x).1)⟩
  intro x
  have hl : α*‖P x‖ ≤ ‖(B (P x)).comp Y.subtypeL‖ := hinf ⟨P x,(hp x).1⟩
  rw [htest x] at hl
  have hr : ‖(B x).comp Y.subtypeL‖ ≤ ‖B x‖ :=
    ((B x).comp Y.subtypeL).opNorm_le_bound (B x).opNorm_nonneg (fun y => (B x).le_opNorm y.val)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hα).mpr ((hl.trans hr).trans (B.le_opNorm x))

/-- On a finite block of nested trial and test spaces with one right hand
side, the Galerkin projections act on the actual solutions by the minimum of
the two indices. The inf-sup constant is uniform on this block. -/
theorem heatNestedGalerkinProjections_of_bilinear_internal
    (B : U →L[ℝ] (V →L[ℝ] ℝ)) (I : Finset ℕ) (X : ℕ → Submodule ℝ U) (Y : ℕ → Submodule ℝ V)
    (α : ℝ) (hα : 0<α)
    (hXdim : ∀ i∈I, FiniteDimensional ℝ (X i)) (hYdim : ∀ i∈I, FiniteDimensional ℝ (Y i))
    (hd : ∀ i∈I, Module.finrank ℝ (X i)=Module.finrank ℝ (Y i))
    (hinf : ∀ i∈I, ∀ z : X i, α*‖z‖ ≤ ‖(B z.val).comp (Y i).subtypeL‖)
    (hX : ∀ i∈I, ∀ j∈I, i≤j → X i ≤ X j)
    (hY : ∀ i∈I, ∀ j∈I, i≤j → Y i ≤ Y j)
    (ℓ : V →L[ℝ] ℝ) (x : ℕ → U) (hx : ∀ i∈I, x i ∈ X i)
    (hsol : ∀ i∈I, ∀ y : Y i, B (x i) y.val = ℓ y.val) :
    ∃ P : ℕ → U →L[ℝ] U, (∀ i∈I, ‖P i‖≤‖B‖/α) ∧
      ∀ i∈I, ∀ j∈I, P i (x j)=x (min i j) := by
  classical
  let make (i) (hi : i∈I) := by
    letI := hXdim i hi
    letI := hYdim i hi
    exact heatBilinearGalerkinProjectionInternal B (X i) (Y i) α hα (hinf i hi) (hd i hi)
  let P (i) := if hi : i∈I then make i hi else 0
  have he (i) (hi : i∈I) : P i = make i hi := dite_eq_left hi
  have hprops (i) (hi : i∈I) :
      ‖P i‖≤‖B‖/α ∧ (∀ z, P i z ∈ X i ∧ ∀ y : Y i, B (P i z) y.val=B z y.val) ∧
      (∀ z∈X i, P i z=z) := by
    let := hXdim i hi
    let := hYdim i hi
    rw [he i hi]
    have h := heatBilinearGalerkinProjection_properties_internal B (X i) (Y i) α hα (hinf i hi) (hd i hi)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  refine ⟨P,fun i hi => (hprops i hi).1,?_⟩
  intro i hi j hj
  by_cases hij : i≤j
  · rw [min_eq_left hij]
    let z : X i := ⟨P i (x j),((hprops i hi).2.1 (x j)).1⟩
    let w : X i := ⟨x i,hx i hi⟩
    apply congrArg Subtype.val (restricted_injective B (X i) (Y i) α hα (hinf i hi) (a₁ := z) (a₂ := w) ?_)
    apply ContinuousLinearMap.ext
    intro y
    change B (P i (x j)) y.val = B (x i) y.val
    exact (((hprops i hi).2.1 (x j)).2 y).trans ((hsol j hj ⟨y.val,hY i hi j hj hij y.property⟩).trans (hsol i hi y).symm)
  · have hji := (lt_of_not_ge hij).le
    rw [min_eq_right hji]
    exact (hprops i hi).2.2 _ (hX j hj i hi hji (hx j hj))

end SpaceTimeOptimality.Optimality
