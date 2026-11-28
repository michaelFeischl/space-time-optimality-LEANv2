module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBIncidentCellCount
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellEdgeMeanComparison
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexStarsConnectedInternal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Uniform physical cell-mean comparisons along finite planar vertex stars. -/

public section

open Set MeasureTheory Metric TopologicalSpace Classical

namespace SpaceTimeOptimality.Optimality

private theorem dist_le_card_mul_of_chain {ι : Type*} [Finite ι] (R : ι → ι → Prop)
    {X : Type*} [PseudoMetricSpace X] (f : ι → X) {D : ℝ} (hD : 0≤D)
    (edge : ∀ {u v}, R u v → dist (f u) (f v)≤D) {i j : ι} (chain : Relation.ReflTransGen R i j) :
    dist (f i) (f j) ≤ Nat.card ι * D := by
  classical
  let G := SimpleGraph.fromRel R
  have reach : G.Reachable i j := by
    induction chain with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ he prev =>
      by_cases h : x=y
      · exact h ▸ prev
      · exact prev.trans (show G.Adj x y from ⟨h,Or.inl he⟩).reachable
  have bound {x y : ι} (w : G.Walk x y) : dist (f x) (f y) ≤ (w.length : ℝ)*D := by
    induction w with
    | nil => simp
    | @cons x y z h p ih =>
      have adj := (SimpleGraph.fromRel_adj R x y).mp h
      have le : dist (f x) (f y)≤D := adj.2.elim edge fun hr => dist_comm (f y) (f x) ▸ edge hr
      apply (dist_triangle _ (f y) _).trans
      exact (add_le_add le ih).trans_eq (by simp [add_mul,add_comm])
  obtain ⟨w,hw⟩ := reach.exists_isPath
  exact (bound w).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw.length_lt_natCard.le) hD)

/-- For any two cells in a common vertex star, their smooth volume means
differ by at most a shape-only multiple of the energy on the star. -/
theorem PlaneNVBMeshV2.smooth_vertex_star_mean_sq
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) {σ : ℝ} (hs : 0 < σ)
    (shape : ∀ i : Fin M.val.leafNodes.length, let K := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
      diam K^2 ≤ σ*volume.real K)
    (f : NVBPlane → ℝ) (cf : ContDiff ℝ 1 f) (z : NVBPlane) :
    let B := fun i : Fin M.val.leafNodes.length => a.nodeTriangle (M.val.leafNodes.get i)
    let star := {i : Fin M.val.leafNodes.length // z ∈ range (B i).triangle.points}
    let energy := fun i => ∫ x in (B i).triangle.closedInterior, ‖fderiv ℝ f x‖^2
    ∀ i j : star, ((⨍ x in (B i.val).triangle.closedInterior,f x) -
      ⨍ x in (B j.val).triangle.closedInterior,f x)^2 ≤
      (σ*volume.real (closedBall (0:NVBPlane) 1))^2 * (σ * ∑ k : star, energy k.val) := by
  classical
  intro B star energy i j
  let m := fun i : star => ⨍ x in (B i.val).triangle.closedInterior,f x
  let H := ∑ k : star,energy k.val
  let D := Real.sqrt (σ*H)
  let R := fun u v : star => ∃ d e : Fin 3, (v.val,e)∈M.facetNeighborsInternal u.val d ∧
    z ∈ range ((B u.val).triangle.faceOpposite d).points
  have pos (k) : 0 ≤ energy k := integral_nonneg fun _ => sq_nonneg _
  have hH : 0≤H := Finset.sum_nonneg fun _ _ => pos _
  have each (u : star) (d : Fin 3) :
      let edge := ((B u.val).triangle.faceOpposite d).closedInterior
      ((⨍ x in edge,f x ∂μH[1])-m u)^2 ≤ σ*H/4 := by
    intro e
    let V := volume.real (B u.val).triangle.closedInterior
    have hv : 0<V := (B u.val).area_pos_internal
    have h := (B u.val).smooth_cell_edge_mean_sq d f cf
    have he : energy u.val ≤ H := Finset.single_le_sum (fun (k:star) _ => pos k.val) (Finset.mem_univ u)
    have h₁ := mul_le_mul_of_nonneg_right (shape u.val) (pos u.val)
    have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg hs.le hv.le)
    apply (le_of_mul_le_mul_left _ (show 0 < 4*V by positivity))
    apply h.trans (h₁.trans (h₂.trans_eq (by ring)))
  have adj {u v} (h : R u v) : dist (m u) (m v) ≤ D := by
    obtain ⟨d,e,h,_⟩ := h
    have hu := each u d
    have hv := each v e
    have eq := (M.facetNeighbors_intersection_internal u.val d (v.val,e) h).2
    rw [←eq] at hv
    rw [Real.dist_eq,←Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have num (x y b A : ℝ) (hx : (b-x)^2 ≤ A/4) (hy : (b-y)^2 ≤ A/4) : (x-y)^2≤A := by
      nlinarith only [hx,hy,sq_nonneg ((b-x)+(b-y))]
    exact num _ _ _ _ hu hv
  have major := dist_le_card_mul_of_chain R m (Real.sqrt_nonneg _) (fun h => adj h) (planeNVBLocalLipschitzStars_internal a M z i j)
  have incl (u : star) : z ∈ (B u.val).triangle.closedInterior := by
    obtain ⟨k,hk⟩ := u.property
    exact (congrArg (fun x : NVBPlane => x ∈ (B u.val).triangle.closedInterior) hk).mp ((B u.val).triangle.point_mem_closedInterior k)
  have card := Nat.card_le_card_of_injective (fun u : star => (⟨u.val,incl u⟩ :
    {t : Fin M.val.leafNodes.length // z ∈ (B t).triangle.closedInterior})) (fun _ _ eq => Subtype.ext (congrArg (fun k : {t : Fin M.val.leafNodes.length // z ∈ (B t).triangle.closedInterior} => k.val) eq))
  have mc := M.incident_count_le hs shape z
  have cr : (Nat.card star:ℝ) ≤ σ*volume.real (closedBall (0:NVBPlane) 1) := (show (Nat.card star:ℝ)≤_ by exact_mod_cast card).trans mc
  have le := major.trans (mul_le_mul_of_nonneg_right cr (Real.sqrt_nonneg _))
  have sq := pow_le_pow_left₀ dist_nonneg le 2
  rw [Real.dist_eq,sq_abs,mul_pow,show D^2 = σ*H from Real.sq_sqrt (mul_nonneg hs.le hH)] at sq
  exact sq

end SpaceTimeOptimality.Optimality
