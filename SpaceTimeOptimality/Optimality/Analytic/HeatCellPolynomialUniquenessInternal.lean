module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwisePolynomialFESpaceInternal
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial

/-! A polynomial on a full-dimensional physical cell is determined by its
almost-everywhere value on the part of the cell inside the open domain. -/

public section

open Set MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace SpaceTimeOptimality.Optimality

private theorem polynomial_eq_of_eqOn_open (n : ℕ)
    (q r : MvPolynomial (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU : IsOpen U) (hne : U.Nonempty)
    (heq : EqOn
      (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) q)
      (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) r) U) : q = r := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  have hV : IsOpen (e '' U) := e.isOpenMap U hU
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp hV (e x) ⟨x,hx,rfl⟩
  apply MvPolynomial.funext_set s
  · intro i
    exact infinite_of_mem_nhds (e x i) ((hs i).1.mem_nhds (hs i).2)
  · intro y hy
    have hU' : e.symm y ∈ U := by
      have hmem : y ∈ e '' U := hsub hy
      obtain ⟨z,hz,hzy⟩ := hmem
      simpa [← hzy] using hz
    have h := heq hU'
    have he : (fun i => (e.symm y) i) = y := e.apply_symm_apply y
    simpa only [he] using h

theorem heatCellPolynomial_ae_unique_of_interior_internal
    (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (T : Set (EuclideanSpace ℝ (Fin n)))
    (hsub : interior T ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (interior T).Nonempty)
    (q r : MvPolynomial (Fin n) ℝ)
    (hAE : (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) q)
       =ᵐ[((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).restrict T)]
       (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) r)) :
    q = r := by
  have hAE' :
      (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) q)
       =ᵐ[volume.restrict (interior T)]
       (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) r) := by
    have h := ae_restrict_of_ae_restrict_of_subset interior_subset hAE
    rwa [Measure.restrict_restrict_of_subset hsub] at h
  have hcont (p : MvPolynomial (Fin n) ℝ) :
      Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        MvPolynomial.eval (fun i => x i) p) := by
    exact p.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))
  have hEq := Measure.eqOn_open_of_ae_eq hAE' isOpen_interior
    (hcont q).continuousOn (hcont r).continuousOn
  exact polynomial_eq_of_eqOn_open n q r (interior T) isOpen_interior hne hEq

/-- The exact FE value-germ map is injective whenever the physical cell has
nonempty interior contained in the domain. This is the generic geometric
interface used below for actual simplex cells. -/
theorem heatCellPolynomialValueGerm_injective_of_interior_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (p : {q : ℕ // 1 ≤ q}) (T : Set (EuclideanSpace ℝ (Fin n.val)))
    (hsub : interior T ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n.val))))
    (hne : (interior T).Nonempty) :
    Function.Injective (heatCellPolynomialValueGermInternal n Ω p T) := by
  intro q r h
  apply Subtype.ext
  apply heatCellPolynomial_ae_unique_of_interior_internal n.val Ω T hsub hne
  exact Germ.coe_eq.mp h

/-- The existing FE condition supplies a unique degree-bounded polynomial
witness on any cell with full-dimensional interior in the source domain. -/
theorem heatCellPolynomialWitness_existsUnique_of_interior_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (p : {q : ℕ // 1 ≤ q}) (T : Set (EuclideanSpace ℝ (Fin n.val)))
    (hsub : interior T ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n.val))))
    (hne : (interior T).Nonempty)
    (u : SpatialH10 n Ω) (hu : heatCellwiseDegreeLE n Ω p T u) :
    ∃! q : MvPolynomial.restrictTotalDegree (Fin n.val) ℝ p.val,
      heatCellPolynomialValueGermInternal n Ω p T q =
        heatCellSobolevValueGermInternal n Ω T u := by
  obtain ⟨q,hdegree,hAE⟩ := hu
  let q' : MvPolynomial.restrictTotalDegree (Fin n.val) ℝ p.val :=
    ⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdegree⟩
  refine ⟨q', ?_, ?_⟩
  · exact Germ.coe_eq.mpr (hAE.mono fun _ hx => hx.symm)
  · intro other hother
    exact (heatCellPolynomialValueGerm_injective_of_interior_internal
      n Ω p T hsub hne)
        (hother.trans (Germ.coe_eq.mpr (hAE.mono fun _ hx => hx.symm)).symm)

end SpaceTimeOptimality.Optimality
