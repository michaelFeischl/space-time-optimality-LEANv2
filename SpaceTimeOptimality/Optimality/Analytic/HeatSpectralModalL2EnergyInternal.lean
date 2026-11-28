module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralModalEnergyInternal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact time-integrated modal energies for one common stiffness basis.
The basis precedes the time interval and all functions; no dimension-dependent
constant or additional integrability hypothesis occurs. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem norm_sq_integral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (u : Lp E 2 (volume.restrict (Ioo a b))) :
    ‖u‖^2 = ∫ t in Ioo a b, ‖u t‖^2 := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem integrate_coordinates {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (c : ι → E →L[ℝ] ℝ) (e : ι → ℝ) (a b : ℝ)
    (u : Lp E 2 (volume.restrict (Ioo a b))) :
    (∫ t in Ioo a b, ∑ i, e i * (c i (u t))^2) =
      ∑ i, e i * ‖(c i).compLp u‖^2 := by
  have hAE : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ∀ i, ((c i).compLp u) t = c i (u t) := by
    exact Filter.eventually_all.2 (fun i => (c i).coeFn_compLp u)
  have hInt (i : ι) : Integrable
      (fun t => e i * ‖((c i).compLp u) t‖^2)
      (volume.restrict (Ioo a b)) := by
    apply Integrable.const_mul
    simpa only [real_inner_self_eq_norm_sq] using
      L2.integrable_inner (𝕜 := ℝ) ((c i).compLp u) ((c i).compLp u)
  calc
    _ = ∫ t in Ioo a b, ∑ i, e i * ‖((c i).compLp u) t‖^2 := by
      apply integral_congr_ae
      filter_upwards [hAE] with t ht
      apply Finset.sum_congr rfl
      intro i _
      rw [ht i, Real.norm_eq_abs, sq_abs]
    _ = ∑ i, ∫ t in Ioo a b, e i * ‖((c i).compLp u) t‖^2 :=
      integral_finsetSum Finset.univ (fun i _ => hInt i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, ← norm_sq_integral]

/-- A common mass-orthonormal stiffness basis diagonalizes the actual Bochner
energy, mass and restricted pivot-dual integrals on every physical time slab.
The dual expression is the norm of the actual functional on the energy space. -/
theorem heatSpectral_modalL2Energy_internal
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : E →L[ℝ] H) (hJ : Function.Injective J) :
    let N := Module.finrank ℝ E
    ∃ (eig : Fin N → ℝ) (φ : Fin N → E),
      let c := fun i => (innerSL ℝ (J (φ i))).comp J
      (∀ i, 0 < eig i) ∧
      (∀ x : E, (∑ i, c i x • φ i) = x) ∧
      (∀ x : E, ‖x‖^2 = ∑ i, eig i * (c i x)^2) ∧
      (∀ x : E, ‖J x‖^2 = ∑ i, (c i x)^2) ∧
      (∀ x : E, ‖(innerSL ℝ (J x)).comp J‖^2 =
        ∑ i, (eig i)⁻¹ * (c i x)^2) ∧
      ∀ (a b : ℝ) (u : Lp E 2 (volume.restrict (Ioo a b))),
        ‖u‖^2 = (∑ i, eig i * ‖(c i).compLp u‖^2) ∧
        ‖J.compLp u‖^2 = (∑ i, ‖(c i).compLp u‖^2) ∧
        (∫ t in Ioo a b, ‖(innerSL ℝ (J (u t))).comp J‖^2) =
          ∑ i, (eig i)⁻¹ * ‖(c i).compLp u‖^2 := by
  intro N
  obtain ⟨eig, φ, hp, hspan, henergy, hmass, hdual⟩ :=
    heatSpectral_modalEnergy_internal J hJ
  refine ⟨eig, φ, hp, hspan, henergy, hmass, hdual, ?_⟩
  intro a b u
  let c := fun i => (innerSL ℝ (J (φ i))).comp J
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sq_integral]
    calc
      _ = ∫ t in Ioo a b, ∑ i, eig i * (c i (u t))^2 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => henergy (u t))
      _ = _ := integrate_coordinates c eig a b u
  · rw [norm_sq_integral]
    calc
      _ = ∫ t in Ioo a b, ∑ i, (c i (u t))^2 := by
        apply integral_congr_ae
        filter_upwards [J.coeFn_compLp u] with t ht
        rw [ht]
        exact hmass (u t)
      _ = _ := by
        simpa only [one_mul] using
          integrate_coordinates c (fun _ => 1) a b u
  · calc
      _ = ∫ t in Ioo a b, ∑ i, (eig i)⁻¹ * (c i (u t))^2 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => hdual (u t))
      _ = _ := integrate_coordinates c (fun i => (eig i)⁻¹) a b u

end SpaceTimeOptimality.Optimality
