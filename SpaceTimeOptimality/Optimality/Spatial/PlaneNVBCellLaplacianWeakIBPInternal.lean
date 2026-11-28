module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellWeakIBPInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianBridgeInternal

public section

open MeasureTheory MvPolynomial TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The genuine cell weak gradient paired with the physical polynomial gradient
equals the negative value pairing with the coordinate polynomial Laplacian. -/
theorem planeNVBCell_polynomial_laplacian_weakIBP_internal
    (t : TwoDimNVBTriangle) (P : MvPolynomial (Fin 2) ℝ)
    (w : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩
      ⟨interior t.triangle.closedInterior, isOpen_interior⟩) :
    let U := interior t.triangle.closedInterior
    let V : Lp ℝ 2 (volume.restrict U) := w.value.val
    let GG : Lp NVBPlane 2 (volume.restrict U) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ ⟨U, isOpen_interior⟩ w
    (∫ x in U, ∑ i : Fin 2,
      (GG x) i * MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i P)) =
      -(∫ x in U, V x *
        MvPolynomial.eval (fun j => x j) (heatCellCoordinateLaplacianInternal 2 P)) := by
  intro U V GG
  classical
  let μ := volume.restrict U
  have hμ : μ ≤ volume.restrict t.triangle.closedInterior :=
    Measure.restrict_mono_set volume interior_subset
  have hpoly (q : MvPolynomial (Fin 2) ℝ) :
      MemLp (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q) 2 μ :=
    (heatSimplexPolynomial_memLp_internal 2 t.triangle q).mono_measure hμ
  have hcoord (i : Fin 2) : MemLp (fun x => (GG x) i) 2 μ := by
    let A : NVBPlane →L[ℝ] ℝ := EuclideanSpace.proj i
    change MemLp (fun x => A (GG x)) 2 μ
    exact A.comp_memLp' (Lp.memLp GG)
  have hleft (i : Fin 2) : Integrable
      (fun x : NVBPlane => (GG x) i *
        MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i P)) μ :=
    (hcoord i).integrable_mul (hpoly _)
  have hright (i : Fin 2) : Integrable
      (fun x : NVBPlane => V x * MvPolynomial.eval (fun j => x j)
        (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) μ :=
    (Lp.memLp V).integrable_mul (hpoly _)
  have hi (i : Fin 2) :
      (∫ x in U, (GG x) i * MvPolynomial.eval (fun j => x j)
        (MvPolynomial.pderiv i P)) =
        -(∫ x in U, V x * MvPolynomial.eval (fun j => x j)
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) := by
    exact planeNVBCell_polynomial_coordinate_weakIBP_internal t
      (MvPolynomial.pderiv i P) i w
  have hLap (x : NVBPlane) :
      MvPolynomial.eval (fun j => x j) (heatCellCoordinateLaplacianInternal 2 P) =
      ∑ i : Fin 2, MvPolynomial.eval (fun j => x j)
        (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) := by
    change MvPolynomial.eval (fun j => x j)
      (∑ i : Fin 2, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = _
    rw [map_sum]
  simp_rw [hLap]
  simp only [Fin.sum_univ_two]
  simp_rw [mul_add]
  rw [integral_add (hleft 0) (hleft 1)]
  rw [integral_add (hright 0) (hright 1)]
  rw [hi 0, hi 1]
  ring

end SpaceTimeOptimality.Optimality

