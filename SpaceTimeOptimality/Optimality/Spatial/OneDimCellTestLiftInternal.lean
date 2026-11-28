module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE
public import Mathlib.Analysis.Distribution.TestFunction

/-! Lift a compact scalar test on a physical cell interior to the spatial
domain through its unique Euclidean coordinate. -/

public section

open TopologicalSpace Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A scalar compact test on a leaf interior, viewed as a one-dimensional
Euclidean test on the physical domain. -/
noncomputable def oneDimCellTestLiftInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    (T : {c : SpatialInterval // c ∈ M.cells})
    (φ : TestFunction (⟨Ioo T.val.left T.val.right, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    TestFunction domain.openDomain ℝ ⊤ := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  have hcon := φ.contDiff.comp e.contDiff
  have hcomp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 1) => φ (e x)) :=
    φ.hasCompactSupport.comp_homeomorph e.toHomeomorph
  have hts : tsupport (fun x : EuclideanSpace ℝ (Fin 1) => φ (e x)) ⊆
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
    have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin 1) => φ (e x)) ⊆
        e ⁻¹' tsupport (φ : ℝ → ℝ) :=
      tsupport_comp_subset_preimage (f := e) (g := (φ : ℝ → ℝ)) e.continuous
    intro x hx
    have hI : e x ∈ Ioo T.val.left T.val.right := φ.tsupport_subset (hsub hx)
    have hbounds := M.cell_inside T.val T.property
    change domain.left < x 0 ∧ x 0 < domain.right
    change T.val.left < x 0 ∧ x 0 < T.val.right at hI
    exact ⟨lt_of_le_of_lt hbounds.1 hI.1, lt_of_lt_of_le hI.2 hbounds.2⟩
  exact ⟨fun x => φ (e x), by simpa only [Function.comp_def] using hcon, hcomp, hts⟩

theorem oneDimCellTestLiftInternal_apply
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    (T : {c : SpatialInterval // c ∈ M.cells})
    (φ : TestFunction (⟨Ioo T.val.left T.val.right, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin 1)) :
    oneDimCellTestLiftInternal domain rootCount M T φ x = φ (x 0) := by
  rfl

theorem oneDimCellTestLiftInternal_fderiv_coordinate
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    (T : {c : SpatialInterval // c ∈ M.cells})
    (φ : TestFunction (⟨Ioo T.val.left T.val.right, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (oneDimCellTestLiftInternal domain rootCount M T φ :
      EuclideanSpace ℝ (Fin 1) → ℝ) x (EuclideanSpace.single 0 1) =
      deriv (φ : ℝ → ℝ) (x 0) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  have h := fderiv_comp (x := x)
    (φ.contDiff.differentiable (by simp) (e x)) e.differentiableAt
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => φ (e y)) x =
    (fderiv ℝ (φ : ℝ → ℝ) (e x)).comp (fderiv ℝ (e : _ → ℝ) x) at h
  change (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => φ (e y)) x)
    (EuclideanSpace.single 0 1) = deriv (φ : ℝ → ℝ) (e x)
  rw [h]
  have he : fderiv ℝ (e : EuclideanSpace ℝ (Fin 1) → ℝ) x = e :=
    e.hasFDerivAt.fderiv
  rw [he]
  simp [e, EuclideanSpace.single]

end SpaceTimeOptimality.Optimality
