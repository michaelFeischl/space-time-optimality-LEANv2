module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralStiffnessMassModesInternal

/-! Diagonal formulas in the common finite element space for both parts
of the parabolic graph norm and the physical mass norm. -/

public section

open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem diagonal_energy {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [DecidableEq ι] (v : ι → V) (e : ι → ℝ)
    (hv : ∀ i j,⟪v i,v j⟫_ℝ=if i=j then e i else 0) (a : ι → ℝ) :
    ‖∑ i,a i • v i‖^2=∑ i,e i*(a i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp <;> ring
  · intro j _ h
    simp [h,Ne.symm h]
  · simp

/-- A single mass-orthonormal basis recovers the original energy,
mass, and restricted pivot dual norm. The bounds are equalities and
hence have no dependence on the dimension or the eigenvalues. -/
theorem heatSpectral_modalEnergy_internal {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : E →L[ℝ] H) (hJ : Function.Injective J) :
    let N := Module.finrank ℝ E
    ∃ (eig : Fin N → ℝ) (φ : Fin N → E),
      let a := fun (x : E) (i : Fin N) => ⟪J (φ i),J x⟫_ℝ
      (∀ i,0<eig i) ∧
      (∀ x : E,(∑ i,a x i • φ i)=x) ∧
      (∀ x : E,‖x‖^2=∑ i,eig i*(a x i)^2) ∧
      (∀ x : E,‖J x‖^2=∑ i,(a x i)^2) ∧
      (∀ x : E,‖(innerSL ℝ (J x)).comp J‖^2=∑ i,(eig i)⁻¹*(a x i)^2) := by
  intro N
  obtain ⟨eig,φ,hp,hm,he,hspan,hadj⟩ := heatSpectral_stiffnessMassModes_internal J hJ
  refine ⟨eig,φ,?_⟩
  intro a
  refine ⟨hp,hspan,?_,?_,?_⟩
  · intro x
    exact (congrArg (fun y : E => ‖y‖^2) (hspan x)).symm.trans (diagonal_energy φ eig he (a x))
  · intro x
    have e := congrArg (fun v : E => J v) (hspan x)
    simp only [map_sum,map_smul] at e
    rw [← e]
    simpa only [one_mul] using diagonal_energy (fun i => J (φ i)) (fun _ => 1) hm (a x)
  · intro x
    have d : (innerSL ℝ (J x)).comp J=innerSL ℝ (J.adjoint (J x)) := by
      ext z
      exact (J.adjoint_inner_left z (J x)).symm
    have hnorm : ‖innerSL ℝ (J.adjoint (J x))‖=‖J.adjoint (J x)‖ :=
      (InnerProductSpace.toDual ℝ E).norm_map _
    have e := congrArg (fun y : E => J.adjoint (J y)) (hspan x)
    simp only [map_sum,map_smul,hadj,smul_smul] at e
    rw [d,hnorm,← e]
    refine (diagonal_energy φ eig he (fun i => a x i*(eig i)⁻¹)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(hp i).ne']

end SpaceTimeOptimality.Optimality
