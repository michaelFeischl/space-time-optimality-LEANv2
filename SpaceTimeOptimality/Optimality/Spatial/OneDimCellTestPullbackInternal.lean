module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellTestLiftInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellCoordinateIntegralInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPolynomialLocalTestIntegralMulDerivInternal

/-! Pull compact spatial tests back to the physical scalar interval. -/

public section

open TopologicalSpace Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A compact smooth Euclidean test supported in a cell interior induces a
compact smooth real-interval test by the physical coordinate chart. -/
noncomputable def oneDimCellTestPullbackInternal
    (T : SpatialInterval) (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hgdiff : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgcomp : HasCompactSupport g)
    (hgsupp : tsupport g ⊆
      {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right}) :
    TestFunction (⟨Ioo T.left T.right, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let s : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := e.symm
  have hd := hgdiff.comp s.contDiff
  have hc : HasCompactSupport (fun t : ℝ => g (s t)) :=
    hgcomp.comp_homeomorph s.toHomeomorph
  have hs : tsupport (fun t : ℝ => g (s t)) ⊆ Ioo T.left T.right := by
    have hsub : tsupport (fun t : ℝ => g (s t)) ⊆ s ⁻¹' tsupport g :=
      tsupport_comp_subset_preimage (f := s) (g := g) s.continuous
    intro t ht
    have hx := hgsupp (hsub ht)
    change T.left < (s t) 0 ∧ (s t) 0 < T.right at hx
    simpa [s, e] using hx
  exact ⟨fun t => g (s t), by simpa only [Function.comp_def] using hd, hc, hs⟩

theorem oneDimCellTestPullbackInternal_apply
    (T : SpatialInterval) (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hgdiff : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgcomp : HasCompactSupport g)
    (hgsupp : tsupport g ⊆
      {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right})
    (t : ℝ) :
    oneDimCellTestPullbackInternal T g hgdiff hgcomp hgsupp t =
      g (EuclideanSpace.single 0 t) := by
  change g ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm t) = _
  congr 1
  ext i
  fin_cases i
  simp [EuclideanSpace.single]

theorem oneDimCellTestPullbackInternal_deriv
    (T : SpatialInterval) (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hgdiff : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgcomp : HasCompactSupport g)
    (hgsupp : tsupport g ⊆
      {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right})
    (t : ℝ) :
    deriv (oneDimCellTestPullbackInternal T g hgdiff hgcomp hgsupp : ℝ → ℝ) t =
      fderiv ℝ g (EuclideanSpace.single 0 t) (EuclideanSpace.single 0 1) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let s : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := e.symm
  have hst : s t = EuclideanSpace.single 0 t := by
    ext i
    fin_cases i
    simp [s, e, EuclideanSpace.single]
  have h := fderiv_comp_deriv (x := t)
    (hgdiff.differentiable (by simp) (s t)) s.differentiableAt
  change deriv (fun y : ℝ => g (s y)) t = fderiv ℝ g (s t) (deriv (s : ℝ → _) t) at h
  change deriv (fun y : ℝ => g (s y)) t =
    fderiv ℝ g (EuclideanSpace.single 0 t) (EuclideanSpace.single 0 1)
  rw [← hst, h]
  have hs : deriv (s : ℝ → EuclideanSpace ℝ (Fin 1)) t = s 1 :=
    s.hasDerivAt.deriv
  rw [hs]
  congr 1
  ext i
  fin_cases i
  simp [s, e, EuclideanSpace.single]

end SpaceTimeOptimality.Optimality
