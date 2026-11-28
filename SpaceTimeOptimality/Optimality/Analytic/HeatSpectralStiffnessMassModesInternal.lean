module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Positive stiffness modes for a finite-dimensional energy Hilbert space
with its injective L² realization. No conforming finite element dimension or
lower bound on a generalized eigenvalue is assumed. -/

public section

open scoped InnerProductSpace
open Finset

namespace SpaceTimeOptimality.Optimality

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Mass-orthonormal stiffness eigenmodes span the full energy space.
The last identity gives the Riesz representative of the restricted dual
pairing, with reciprocal stiffness eigenvalue. -/
theorem heatSpectral_stiffnessMassModes_internal (J : E →L[ℝ] H) (hinj : Function.Injective J) :
    let N := Module.finrank ℝ E
    ∃ (eig : Fin N → ℝ) (φ : Fin N → E),
      (∀ i,0<eig i) ∧ (∀ i j,⟪J (φ i),J (φ j)⟫_ℝ=if i=j then 1 else 0) ∧
      (∀ i j,⟪φ i,φ j⟫_ℝ=if i=j then eig i else 0) ∧
      (∀ x : E,(∑ i,⟪J (φ i),J x⟫_ℝ • φ i)=x) ∧
      ∀ i,J.adjoint (J (φ i))=(eig i)⁻¹ • φ i := by
  intro N
  let A := (J.adjoint.comp J).toLinearMap
  have hA : A.IsSymmetric := by
    intro x y
    change ⟪J.adjoint (J x),y⟫_ℝ=⟪x,J.adjoint (J y)⟫_ℝ
    rw [J.adjoint_inner_left,J.adjoint_inner_right]
  let e := hA.eigenvectorBasis (n:=N) rfl
  let m := hA.eigenvalues (n:=N) rfl
  have eigene (i : Fin N) : J.adjoint (J (e i))=m i • e i := hA.apply_eigenvectorBasis rfl i
  have mass (i : Fin N) (x : E) : ⟪J (e i),J x⟫_ℝ=m i*⟪e i,x⟫_ℝ := by
    rw [← J.adjoint_inner_left,eigene,real_inner_smul_left]
  have pos (i : Fin N) : 0<m i := by
    have h := mass i (e i)
    rw [e.inner_eq_ite,if_pos rfl,mul_one,real_inner_self_eq_norm_sq] at h
    have hn : J (e i)≠0 := by
      intro he
      have hz := hinj (he.trans (map_zero J).symm)
      exact (e.orthonormal.ne_zero i) hz
    exact h ▸ sq_pos_of_pos (norm_pos_iff.mpr hn)
  let r := fun i => Real.sqrt (m i)
  let φ := fun i => (r i)⁻¹ • e i
  have hr i : 0<r i := Real.sqrt_pos.mpr (pos i)
  have hsq i : r i^2=m i := Real.sq_sqrt (pos i).le
  refine ⟨fun i => (m i)⁻¹,φ,(fun i => inv_pos.mpr (pos i)),?_,?_,?_,?_⟩
  · intro i j
    simp only [φ,map_smul,real_inner_smul_left,real_inner_smul_right,mass,e.inner_eq_ite]
    by_cases h : i=j
    · subst j
      simp only [if_pos,mul_one]
      rw [← hsq]
      field_simp [(hr i).ne']
    · simp [h]
  · intro i j
    simp only [φ,real_inner_smul_left,real_inner_smul_right,e.inner_eq_ite]
    by_cases h : i=j
    · subst j
      simp only [if_pos,mul_one]
      rw [← hsq]
      ring
    · simp [h]
  · intro x
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e.sum_repr' x)
    simp only [φ,map_smul,real_inner_smul_left,mass,smul_smul]
    congr 1
    rw [← hsq]
    field_simp [(hr i).ne']
  · intro i
    simp only [φ,map_smul,eigene,inv_inv,smul_smul]
    rw [mul_comm]

end SpaceTimeOptimality.Optimality
