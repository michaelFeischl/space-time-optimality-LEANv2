module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedCellInterpolation

/-! Agreement of the assembled marked interpolant on all cell intersections. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- All lattice interpolants built from the same physical function agree at
every vertex that their triangles have in common. -/
theorem TwoDimNVBTriangle.interpolateLattice_eval_vertex (B : TwoDimNVBTriangle) {p : ℕ}
    (hp : 0<p) (f : NVBPlane → ℝ) (i : Fin 3) :
    MvPolynomial.eval (fun j => B.triangle.points i j)
        (B.interpolateLattice hp (fun b => f (B.latticePoint b))).val = f (B.triangle.points i) := by
  have ne (j : Fin 3) : j≠j+1 := by decide +revert
  obtain ⟨m,hm⟩ := B.exists_edge_latticePoint hp i (i+1) (ne i) (0 : Fin (p+1))
  simpa [hm] using B.eval_interpolateLattice hp (fun b => f (B.latticePoint b)) m

/-- Physical cell polynomials from shared nodal data glue at all points of a
conforming triangle intersection. -/
theorem TwoDimNVBTriangle.interpolateLattice_eqOn_intersection
    (T U : TwoDimNVBTriangle) {p : ℕ} (hp : 0<p) (f : NVBPlane → ℝ)
    (hdiff : T.triangle.closedInterior ≠ U.triangle.closedInterior)
    (hinter : T.triangle.closedInterior ∩ U.triangle.closedInterior =
      convexHull ℝ (range T.triangle.points ∩ range U.triangle.points)) :
    Set.EqOn (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) (T.interpolateLattice hp (fun b => f (T.latticePoint b))).val)
      (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) (U.interpolateLattice hp (fun b => f (U.latticePoint b))).val)
      (T.triangle.closedInterior ∩ U.triangle.closedInterior) := by
  let F := fun B : TwoDimNVBTriangle => B.interpolateLattice hp (fun b => f (B.latticePoint b))
  let E := range T.triangle.points ∩ range U.triangle.points
  have single {z v : NVBPlane} (hz : z ∈ convexHull ℝ E) (hv : v ∈ E) (only : E ⊆ {v}) :
      MvPolynomial.eval (fun j => z j) (F T).val=MvPolynomial.eval (fun j => z j) (F U).val := by
    have hit : z=v := by simpa only [convexHull_singleton,mem_singleton_iff] using convexHull_mono only hz
    subst z
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hv
    have et := T.interpolateLattice_eval_vertex hp f i
    have eu := U.interpolateLattice_eval_vertex hp f j
    rw [hi] at et
    rw [hj] at eu
    exact et.trans eu.symm
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, T.triangle.points k ∉ range U.triangle.points := by
    by_contra! hall
    have hsub : range T.triangle.points ⊆ range U.triangle.points := by rintro _ ⟨i,rfl⟩; exact hall i
    have eq := T.triangle.independent.injective.range_eq_range_iff_subset.mpr hsub
    exact hdiff (by rw [←T.triangle.convexHull_eq_closedInterior,←U.triangle.convexHull_eq_closedInterior,eq])
  let a := k+1
  let b := k+2
  have ne (x : Fin 3) : x+1≠x+2 := by decide +revert
  have hab : a≠b := ne k
  have cases3 (x y : Fin 3) : y=x ∨ y=x+1 ∨ y=x+2 := by decide +revert
  have all (j : Fin 3) : j=k ∨ j=a ∨ j=b := cases3 k j
  have sub : E ⊆ {T.triangle.points a,T.triangle.points b} := by
    rintro x ⟨⟨j,rfl⟩,hU⟩
    rcases all j with e|e|e
    · exact (hk (e ▸ hU)).elim
    · exact Or.inl (congrArg _ e)
    · exact Or.inr (congrArg _ e)
  intro x hx
  have he : x ∈ convexHull ℝ E := hinter ▸ hx
  by_cases ha : T.triangle.points a ∈ E
  · by_cases hb : T.triangle.points b ∈ E
    · obtain ⟨c,hc⟩ := ha.2
      obtain ⟨d,hd⟩ := hb.2
      have hcd : c≠d := by
        intro e
        exact hab (T.triangle.independent.injective (hc.symm.trans ((congrArg _ e).trans hd)))
      have hm := convexHull_mono sub he
      rw [convexHull_pair,segment_eq_image_lineMap] at hm
      obtain ⟨s,_,rfl⟩ := hm
      exact T.polynomial_traces_eq_of_edge_nodal_values U hp a b c d hab hcd hc.symm hd.symm f _ _
        (fun m => T.eval_interpolateLattice hp _ m) (fun m => U.eval_interpolateLattice hp _ m) s
    · apply single he ha
      intro y hy
      rcases sub hy with h|h
      · exact h
      · exact (hb (h ▸ hy)).elim
  · by_cases hb : T.triangle.points b ∈ E
    · apply single he hb
      intro y hy
      rcases sub hy with h|h
      · exact (ha (h ▸ hy)).elim
      · exact h
    · have empty : E=∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
        rcases sub hy with h|h
        · exact ha (h ▸ hy)
        · exact hb (h ▸ hy)
      simp [empty] at he


/-- The assembled polynomial interpolant agrees between leaves at all physical
contact points, including complete common facets. -/
theorem PlaneNVBMeshV2.markedCellPolynomial_eqOn_intersection
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (marked : Finset (PlaneNVBNode r))
    {p : ℕ} (hp : 0<p) (u : SpatialL2 ⟨2,by decide⟩ Ω)
    (l m : PlaneNVBNode r) (hl : l ∈ M.val.leafNodes) (hm : m ∈ M.val.leafNodes) :
    EqOn (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) (M.markedCellPolynomial marked hp l u).val)
      (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) (M.markedCellPolynomial marked hp m u).val)
      ((a.nodeTriangle l).triangle.closedInterior ∩ (a.nodeTriangle m).triangle.closedInterior) := by
  by_cases h : l=m
  · subst m
    exact fun _ _ => rfl
  obtain ⟨hd,hi⟩ := M.property l hl m hm h
  exact (a.nodeTriangle l).interpolateLattice_eqOn_intersection (a.nodeTriangle m) hp
    (fun z => M.markedNodalValue marked p z u) hd hi

end SpaceTimeOptimality.Optimality
