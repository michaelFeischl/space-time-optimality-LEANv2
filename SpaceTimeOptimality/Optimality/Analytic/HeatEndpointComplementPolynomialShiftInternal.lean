module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal

/-! Temporal projection uniqueness and endpoint energy under a genuine polynomial shift. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

theorem heat_temporal_projection_unique_internal (a b : ℝ) (hab : a < b) (k : ℕ)
    (g : Lp Z 2 (volume.restrict (Ioc a b)))
    (P Q : PolynomialModule ℝ Z)
    (hP : ∀ n,k<n → P.coeff n=0) (hQ : ∀ n,k<n → Q.coeff n=0)
    (hp : ∀ S : PolynomialModule ℝ Z, (∀ n,k<n → S.coeff n=0) →
      ⟪g-heatPolynomialModule_evalLp_Ioc_internal a b hab P,
        heatPolynomialModule_evalLp_Ioc_internal a b hab S⟫_ℝ=0)
    (hq : ∀ S : PolynomialModule ℝ Z, (∀ n,k<n → S.coeff n=0) →
      ⟪g-heatPolynomialModule_evalLp_Ioc_internal a b hab Q,
        heatPolynomialModule_evalLp_Ioc_internal a b hab S⟫_ℝ=0) : P=Q := by
  let L := heatPolynomialModule_evalLp_Ioc_internal (E := Z) a b hab
  have hd (n : ℕ) (hn : k<n) : (P-Q).coeff n=0 := by
    change P.coeff n-Q.coeff n=0
    rw [hP n hn,hQ n hn,sub_self]
  have hp' := hp (P-Q) hd
  have hq' := hq (P-Q) hd
  rw [heatTimeMoment_evalLp_sub_internal] at hp' hq'
  have hz : ⟪(g-L Q)-(g-L P),L P-L Q⟫_ℝ=0 := by
    rw [inner_sub_left,hq',hp',sub_self]
  have he : (g-L Q)-(g-L P)=L P-L Q := by abel
  rw [he] at hz
  exact heatPolynomialModule_evalLp_Ioc_injective_internal a b hab
    (sub_eq_zero.mp (inner_self_eq_zero.mp hz))

/-- Adding an actual degree-k polynomial changes only the projected part:
the full orthogonal remainder is still the original data remainder. -/
theorem heat_endpoint_complement_polynomial_shift_energy_internal (a b : ℝ) (hab : a < b) (k : ℕ)
    (g : Lp Z 2 (volume.restrict (Ioc a b)))
    (D : PolynomialModule ℝ Z) (hD : ∀ n,k<n → D.coeff n=0) :
    let L := heatPolynomialModule_evalLp_Ioc_internal (E := Z) a b hab
    ∃ P Q : PolynomialModule ℝ Z,
      (∀ n,k<n → P.coeff n=0) ∧ (∀ n,k<n → Q.coeff n=0) ∧
      (∀ S : PolynomialModule ℝ Z,
        ((∀ n,k<n → S.coeff n=0) ∧
          (∀ U : PolynomialModule ℝ Z, (∀ n,k<n → U.coeff n=0) →
            ⟪g+L D-L S,L U⟫_ℝ=0)) ↔ S=P) ∧
      (∀ S : PolynomialModule ℝ Z,
        ((∀ n,k<n → S.coeff n=0) ∧
          (∀ U : PolynomialModule ℝ Z, (∀ n,k<n → U.coeff n=0) →
            ⟪g-L S,L U⟫_ℝ=0)) ↔ S=Q) ∧
      g+L D-L P=g-L Q ∧
      ‖heatEndpointComplementProjection Z a b hab k (g+L D)‖^2 =
        ‖g-L Q‖^2+(b-a)/((k:ℝ)+1)^2*‖PolynomialModule.eval b P‖^2 := by
  intro L
  obtain ⟨P,⟨hP,hp,he⟩,_⟩ :=
    heatEndpointComplementProjection_energy_existsUnique_internal a b hab k (g+L D)
  let Q := P-D
  have hQ (n : ℕ) (hn : k<n) : Q.coeff n=0 := by
    change P.coeff n-D.coeff n=0
    rw [hP n hn,hD n hn,sub_self]
  have hres : g+L D-L P=g-L Q := by
    change g+L D-L P=g-L (P-D)
    have hsub : L (P-D)=L P-L D := heatTimeMoment_evalLp_sub_internal a b hab P D
    rw [hsub]
    abel
  have hq (U : PolynomialModule ℝ Z) (hU : ∀ n,k<n → U.coeff n=0) :
      ⟪g-L Q,L U⟫_ℝ=0 := by
    rw [← hres]
    exact hp U hU
  refine ⟨P,Q,hP,hQ,?_,?_,hres,?_⟩
  · intro S
    constructor
    · rintro ⟨hS,hs⟩
      exact heat_temporal_projection_unique_internal a b hab k (g+L D) S P hS hP hs hp
    · rintro rfl
      exact ⟨hP,hp⟩
  · intro S
    constructor
    · rintro ⟨hS,hs⟩
      exact heat_temporal_projection_unique_internal a b hab k g S Q hS hQ hs hq
    · rintro rfl
      exact ⟨hQ,hq⟩
  · rw [hres] at he
    exact he

end SpaceTimeOptimality.Optimality
