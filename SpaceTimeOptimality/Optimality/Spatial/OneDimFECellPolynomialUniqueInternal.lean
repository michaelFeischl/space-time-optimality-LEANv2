module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimFE_cellPolynomial_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (T : {c : SpatialInterval // c ∈ M.cells}) :
    ∃! q : Polynomial.degreeLT ℝ (p.val + 1),
      ∀ᵐ y ∂((volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.val.oneDimClosedCell),
        (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
         f y) = q.1.eval (y 0) := by
  classical
  obtain ⟨q, hq⟩ := hu T.val T.property
  refine ⟨q, hq, ?_⟩
  intro r hr
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    {y | T.val.left < y 0 ∧ y 0 < T.val.right}
  have hUOpen : IsOpen U := by
    change IsOpen ((fun y : EuclideanSpace ℝ (Fin 1) => y 0) ⁻¹'
      Ioo T.val.left T.val.right)
    exact isOpen_Ioo.preimage (PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin 1 => ℝ) 0)
  have hinside := M.cell_inside T.val T.property
  have hsub : U ⊆ (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro y hy
    change domain.left < y 0 ∧ y 0 < domain.right
    exact ⟨lt_of_le_of_lt hinside.1 hy.1, lt_of_lt_of_le hy.2 hinside.2⟩
  have hμ : ((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict U) =
      volume.restrict U := Measure.restrict_restrict_of_subset hsub
  have hqOpen : ∀ᵐ y ∂(volume.restrict U),
      (let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
       f y) = q.1.eval (y 0) := by
    rw [← hμ]
    exact (oneDimFE_ae_closedCell_iff_openCell domain T.val).mp hq
  have hrOpen : ∀ᵐ y ∂(volume.restrict U),
      (let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
       f y) = r.1.eval (y 0) := by
    rw [← hμ]
    exact (oneDimFE_ae_closedCell_iff_openCell domain T.val).mp hr
  have hAE : (fun y : EuclideanSpace ℝ (Fin 1) => q.1.eval (y 0))
      =ᵐ[volume.restrict U]
      (fun y : EuclideanSpace ℝ (Fin 1) => r.1.eval (y 0)) := by
    filter_upwards [hqOpen, hrOpen] with y hqy hry
    exact hqy.symm.trans hry
  have hqCont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => q.1.eval (y 0)) :=
    q.1.continuous.comp (PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin 1 => ℝ) 0)
  have hrCont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => r.1.eval (y 0)) :=
    r.1.continuous.comp (PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin 1 => ℝ) 0)
  have hEqOn := Measure.eqOn_open_of_ae_eq hAE hUOpen
    hqCont.continuousOn hrCont.continuousOn
  have hqr : q.1 = r.1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite T.val.left_lt_right).mono
    intro t ht
    let y : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) t
    have hyU : y ∈ U := by simpa [U, y] using ht
    simpa [y] using hEqOn hyU
  exact Subtype.ext hqr.symm


end SpaceTimeOptimality.Optimality
