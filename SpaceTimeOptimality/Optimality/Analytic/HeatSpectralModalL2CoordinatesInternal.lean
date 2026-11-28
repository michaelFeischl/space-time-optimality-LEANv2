module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralModalL2EnergyInternal
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! One common spectral mode family with both reconstruction directions.
This makes modal synthesis preserve the original integrated norm identities. -/
public section
open MeasureTheory Set
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

private theorem coordinates_of_reconstruction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (φ : Fin (Module.finrank ℝ E) → E)
    (c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ)
    (hrec : ∀ x : E, (∑ i, c i x • φ i) = x) :
    ∀ a : Fin (Module.finrank ℝ E) → ℝ, ∀ j,
      c j (∑ i, a i • φ i) = a j := by
  classical
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range φ) := by
    intro x _
    rw [← hrec x]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  have hind : LinearIndependent ℝ φ :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
  intro a j
  exact hind.eq_coords_of_eq (hrec (∑ i, a i • φ i)) j

/-- The same common modal family reconstructs every vector and every coefficient
array, and retains all three pointwise and integrated physical norm identities. -/
theorem heatSpectral_modalL2Coordinates_internal
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : E →L[ℝ] H) (hJ : Function.Injective J) :
    let N := Module.finrank ℝ E
    ∃ (eig : Fin N → ℝ) (φ : Fin N → E),
      let c := fun i => (innerSL ℝ (J (φ i))).comp J
      (∀ i, 0 < eig i) ∧
      (∀ x : E, (∑ i, c i x • φ i) = x) ∧
      (∀ a : Fin N → ℝ, ∀ j, c j (∑ i, a i • φ i) = a j) ∧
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
  obtain ⟨eig, φ, hp, hrec, henergy, hmass, hdual, htime⟩ :=
    heatSpectral_modalL2Energy_internal J hJ
  exact ⟨eig, φ, hp, hrec,
    coordinates_of_reconstruction φ (fun i => (innerSL ℝ (J (φ i))).comp J) hrec,
    henergy, hmass, hdual, htime⟩

end SpaceTimeOptimality.Optimality
