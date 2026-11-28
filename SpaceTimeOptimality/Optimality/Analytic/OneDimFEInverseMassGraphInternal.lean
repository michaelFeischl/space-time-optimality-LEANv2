module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellGradientInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestSpatialEnergyPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedReducedMeshInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFEInverseMassInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSpatialGraphBoundInternal

/-! Uniform spatial inverse mass control on genuinely graded active and
reduced one-dimensional Radau meshes, using the actual H₀¹ weak gradient. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}

open Classical in
/-- The sum of the classical polynomial derivative energies of every actual
FE leaf equals the squared V norm of the same FE function. -/
theorem oneDimFE_sum_cell_derivative_energy_eq_norm_sq_internal
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain roots)
    (u : oneDimConformingFESpaceSubmodule domain roots p M) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    (∑ T : M.cells.toFinset,
      oneDimFECellDerivativeEnergyInternal p M u
        ⟨T.val, List.mem_toFinset.mp T.property⟩) = ‖u.val‖ ^ 2 := by
  classical
  letI : Fact (Bornology.IsBounded (domain.openDomain :
    Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let G : Lp (EuclideanSpace ℝ (Fin 1)) 2
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    SpatialH10.gradient ⟨1, by decide⟩ domain.openDomain u.val
  have hcell (T : M.cells.toFinset) :
      oneDimFECellDerivativeEnergyInternal p M u
        ⟨T.val, List.mem_toFinset.mp T.property⟩ =
      ∫ x in T.val.oneDimClosedCell, ((G x) 0) ^ 2 ∂volume := by
    let cell : {c : SpatialInterval // c ∈ M.cells} :=
      ⟨T.val, List.mem_toFinset.mp T.property⟩
    have hu := oneDimFE_submodule_mem_internal domain roots p M u
    have heq := oneDimFECellGradientCoordinate_eq_polynomialDerivativeLp_internal
      domain roots p M u.val hu cell
    have hG := oneDimFECellGradientCoordinateInternal_ae domain roots M u.val cell
    have hD := oneDimFECellPolynomialDerivativeLpInternal_ae
      domain roots p M u.val hu cell
    rw [heq] at hG
    have hpoint : (fun x => (G x) 0) =ᵐ[volume.restrict T.val.oneDimClosedCell]
        fun x => (oneDimFECellPolynomial domain roots p M u.val hu cell).val.derivative.eval (x 0) := by
      filter_upwards [hG, hD] with x hxG hxD
      have hcoord : oneDimH10GradientCoordinatePointwise domain u.val x = (G x) 0 := by
        simpa [G] using oneDimH10GradientCoordinatePointwise_eq domain u.val x
      exact hcoord.symm.trans (hxG.symm.trans hxD)
    change (∫ x in T.val.oneDimClosedCell,
      ((oneDimFECellPolynomial domain roots p M u.val hu cell).val.derivative.eval (x 0)) ^ 2 ∂volume) = _
    apply integral_congr_ae
    filter_upwards [hpoint] with x hx
    rw [hx]
  have hsum := M.sum_cell_weak_gradient_sq_internal u.val
  change (∑ T : M.cells.toFinset,
      ∫ x in T.val.oneDimClosedCell, ((G x) 0)^2 ∂volume) = ‖u.val‖^2 at hsum
  calc
    _ = ∑ T : M.cells.toFinset,
        ∫ x in T.val.oneDimClosedCell, ((G x) 0)^2 ∂volume :=
      Finset.sum_congr rfl (fun T _ => hcell T)
    _ = _ := hsum

/-- The active inverse spatial mass is bounded uniformly by the actual V
energy on a two-to-one graded interval forest. -/
theorem oneDimFEInverseMass_le_V_sq_graded_internal
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain roots)
    (hgrade : M.IsTwoToOneGraded)
    (u : oneDimConformingFESpaceSubmodule domain roots p M) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimFEInverseMassInternal p M u ≤
      (heatTemporalInverseSquaredConstantInternal (p.val - 1) +
        12 * (p.val : ℝ)^2) * ‖u.val‖^2 := by
  classical
  letI : Fact (Bornology.IsBounded (domain.openDomain :
    Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  have hcomp : ∀ a b, M.AreAdjacentCells a b →
      a.right-a.left ≤ (2:ℝ)*(b.right-b.left) :=
    fun a b h => (hgrade a b h).1
  have hbase := oneDimFEInverseMass_le_internal p M 2 (by norm_num) hcomp u
  have hsum := oneDimFE_sum_cell_derivative_energy_eq_norm_sq_internal p M u
  change (∑ T : M.cells.toFinset,
      oneDimFECellDerivativeEnergyInternal p M u
        ⟨T.val, List.mem_toFinset.mp T.property⟩) = ‖u.val‖^2 at hsum
  rw [hsum] at hbase
  simpa only [show 4 * (1 + (2:ℝ)) * (p.val:ℝ)^2 =
      12 * (p.val:ℝ)^2 by ring] using hbase

/-- The full physical spatial indicator of every trial on an admissible
one-dimensional Radau mesh is controlled by the actual X energy whenever
each active spatial mesh is two-to-one graded. The reduced endpoint meshes
inherit the same grading. -/
theorem oneDimRadauTrial_spatialSq_le_graph_graded_internal
    (Q : OneDimSpaceTimeMesh domain roots tEnd)
    {Cgrad : {c : ℝ // 1 ≤ c}} {CrCFL : {c : ℝ // 0 < c}}
    (hA : Q.IsAdmissible Cgrad CrCFL)
    (hgrade : ∀ i, (Q.spatial i).IsTwoToOneGraded)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let x := oneDimRadauTrialAmbientX_internal domain roots tEnd Q p k u
    (∑ q : Q.PrismTag, oneDimRadauPrismTagSqInternal Q p k u 0 q) ≤
      2 * (2 * (heatTemporalInverseSquaredConstantInternal (p.val - 1) +
        12 * (p.val:ℝ)^2) +
        CrCFL.val * max 1 (heatTemporalInverseSquaredConstantInternal k.val)) *
        heatAmbientXSourceEnergyInternal ⟨1, Nat.zero_lt_one⟩
          domain.openDomain tEnd x := by
  classical
  letI : Fact (Bornology.IsBounded (domain.openDomain :
    Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro x
  let K : ℝ := heatTemporalInverseSquaredConstantInternal (p.val - 1) +
    12 * (p.val:ℝ)^2
  have hK : 0 ≤ K := add_nonneg
    (heatTemporalInverseSquaredConstantInternal_pos _).le
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have hf : ∀ i (v : oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)),
      oneDimFEInverseMassInternal p (Q.spatial i) v ≤ K * ‖v.val‖^2 := by
    intro i v
    exact oneDimFEInverseMass_le_V_sq_graded_internal p (Q.spatial i) (hgrade i) v
  have hr : ∀ i (v : oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i)),
      oneDimFEInverseMassInternal p (Q.reducedSpatial i) v ≤ K * ‖v.val‖^2 := by
    intro i v
    exact oneDimFEInverseMass_le_V_sq_graded_internal p (Q.reducedSpatial i)
      (Q.reducedSpatial_isTwoToOneGraded hgrade i) v
  have h := oneDimRadauTrial_spatialSq_le_graph_of_inverseMass_internal
    Q hA p k K hK hf hr u
  simpa only [K] using h

end SpaceTimeOptimality.Optimality
