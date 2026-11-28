module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalVolumeResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalStiffnessInternal

/-! Nodal Galerkin residual on a completely arbitrary interval forest.
Annihilation of the finite element tests leaves only the cellwise
width-weighted volume density. -/

public section

open Set MeasureTheory Polynomial Classical
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}}
  [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

/-- Spatial half of the projected Radau residual estimate on an ordinary
or a reduced endpoint mesh. The discrete equation is required only on
the actual conforming test space of that forest. -/
theorem OneDimForestMesh.nodalGalerkinResidual_dualBound_internal (M : OneDimForestMesh D roots)
    (p : {q : ℕ // 1≤q}) (W : SpatialH10 n₁ D.openDomain) (hW : W∈oneDimConformingFESpace D roots p M)
    (g : Lp ℝ 2 (volume.restrict (Ioo D.left D.right)))
    (hgal : ∀ z∈oneDimConformingFESpace D roots p M,⟪g,D.h10CoordinateValueInternal z⟫_ℝ=⟪W,z⟫_ℝ) :
    let q := fun c : M.cells.toFinset => (oneDimFECellPolynomial D roots p M W hW ⟨c.val,List.mem_toFinset.mp c.property⟩).val
    ∀ u : SpatialH10 n₁ D.openDomain,|⟪g,D.h10CoordinateValueInternal u⟫_ℝ-⟪W,u⟫_ℝ|≤
      2*Real.sqrt (∑ c : M.cells.toFinset,(c.val.right-c.val.left)^2*
        ∫ t in Ioo c.val.left c.val.right,((g t:ℝ)+(q c).derivative.derivative.eval t)^2)*‖u‖ := by
  intro q u
  obtain ⟨l,hl,hstiff⟩ := M.exists_brokenLaplacian_nodalStiffness_internal p W hW
  obtain ⟨v,e,hv,hc,he,hz,hvol⟩ := M.exists_nodalFE_volumeResidual_internal p u
  let V := D.h10CoordinateValueInternal
  have hres : ⟪g,V u⟫_ℝ-⟪W,u⟫_ℝ=⟪g+l,V (u-v)⟫_ℝ := by
    have hst : ⟪l,V (u-v)⟫_ℝ= -⟪W,u-v⟫_ℝ := by
      linarith only [hstiff (u-v) e hc he hz]
    rw [inner_add_left,hst,map_sub,inner_sub_right,inner_sub_right,hgal v hv]
    ring
  have hp : ⟪g+l,V (u-v)⟫_ℝ=∫ t in Ioo D.left D.right,(g+l) t*V (u-v) t := by
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun t => by change V (u-v) t*(g+l) t=(g+l) t*V (u-v) t; exact mul_comm _ _))
  rw [hres,hp]
  refine (hvol (g+l)).trans_eq ?_
  congr 2
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply integral_congr_ae
  obtain ⟨ha,hb⟩ := M.cell_inside c.val (List.mem_toFinset.mp c.property)
  have h := (Lp.coeFn_add g l).filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)))
  filter_upwards [h,hl c] with t h1 h2
  exact congrArg (·^2) (h1.trans (congrArg (g t+·) h2))

end SpaceTimeOptimality.Optimality
