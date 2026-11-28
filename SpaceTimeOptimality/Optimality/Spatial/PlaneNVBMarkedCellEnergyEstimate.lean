module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedNodalMeanEstimate
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLatticeInterpolationMass
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTriangleShapeEstimates
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal

/-! Shape-uniform local approximation and gradient estimates for the
physical polynomial assembled on a marked spatial mesh. -/

public section

open Set MeasureTheory Metric TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- On each leaf the squared inverse-diameter local error and the classical
gradient energy are bounded by the input energies on the three vertex stars. -/
theorem exists_uniform_marked_cell_estimate (p : {d : ℕ // 1≤d}) (σ : ℝ) (hs : 0 < σ) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (shape : ∀ i : Fin M.val.leafNodes.length, let K := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
        diam K^2 ≤ σ*volume.real K)
      (marks : Finset (PlaneNVBNode r)) (f : TestFunction Ω ℝ ⊤) (u : SpatialL2 ⟨2,by decide⟩ Ω)
      (hu : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u) x) =ᵐ[volume.restrict (Ω : Set NVBPlane)] f)
      (i : Fin M.val.leafNodes.length),
      let T := a.nodeTriangle (M.val.leafNodes.get i)
      let K := T.triangle.closedInterior
      let g := fun k : Fin M.val.leafNodes.length => ∫ x in (a.nodeTriangle (M.val.leafNodes.get k)).triangle.closedInterior,
        ‖fderiv ℝ (f : NVBPlane → ℝ) x‖^2
      let q := M.markedCellPolynomial marks p.property (M.val.leafNodes.get i) u
      let F := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q.val
      (diam K)⁻¹^2 * (∫ x in K,(f x-F x)^2) + (∫ x in K,‖gradient F x‖^2) ≤ C*M.vertexPatchSum g i := by
  classical
  obtain ⟨D,hD,node⟩ := exists_uniform_marked_nodal_mean_bound p.val σ hs
  obtain ⟨A,hA,mass⟩ := exists_uniform_lattice_interpolation_mass_bound p.property
  obtain ⟨H,hH,inverse⟩ := exists_shape_uniform_polynomial_inverse p.val σ hs
  let C := 8+2*A*D+H*A*D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Ω r a M shape marks f u hu i T K g q F
  let d := diam K
  let V := volume.real K
  let m := ⨍ x in K,f x
  let P := M.vertexPatchSum g i
  let c : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val := ⟨MvPolynomial.C m,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩
  let b := q-c
  let J := fun n : TwoDimNVBTriangle.LatticeIndex p.val => M.markedNodalValue marks p.val (T.latticePoint n) u
  let J₀ := fun n => J n-m
  have eqb : T.interpolateLattice p.property J₀=b := by
    have hc : T.interpolateLattice p.property (fun _ => m)=c := by
      simpa only [c,MvPolynomial.eval_C] using T.interpolateLattice_polynomial p.property c
    change T.interpolateLattice p.property (J-(fun _ => m))=_
    rw [map_sub,hc]
    rfl
  have eval (x : NVBPlane) : MvPolynomial.eval (fun j => x j) b.val = F x - m := by simp [b,c,F]
  have gp (k) : 0≤g k := integral_nonneg fun _ => sq_nonneg _
  have pp : 0≤P := M.vertexPatchSum_nonneg gp i
  have norm : ‖J₀‖^2≤D*P := by
    have le : ‖J₀‖≤Real.sqrt (D*P) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro n
      rw [Real.norm_eq_abs,←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (node M shape marks f u hu i _ (T.latticePoint_mem p.property n))
    exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt (mul_nonneg hD.le pp))
  have vm : 0<V := T.area_pos_internal
  have raw := mass T J₀
  rw [eqb] at raw
  simp_rw [eval] at raw
  have massb : (∫ x in K,(F x-m)^2)≤(A*D*P)*V := raw.trans
    ((mul_le_mul_of_nonneg_left norm (mul_nonneg hA.le vm.le)).trans_eq (by ring))
  have gr : ∫ x in K,‖gradient F x‖^2 ≤ (H*A*D)*P := by
    have h := inverse T (shape i) b.val ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp b.property)
    simp_rw [eval] at h
    have dg (x) : gradient (fun y => F y-m) x = gradient F x := by simp [gradient,fderiv_sub_const]
    simp_rw [dg] at h
    apply le_of_mul_le_mul_left _ vm
    exact h.trans ((mul_le_mul_of_nonneg_left massb hH.le).trans_eq (by ring))
  have pcf : ContDiff ℝ 1 (f : NVBPlane → ℝ) := f.contDiff.of_le (by simp)
  have cfF : Continuous F := (TwoDimNVBTriangle.cellBubble_eval_smooth_internal q.val).continuous
  have i₁ : IntegrableOn (fun x => (f x-m)^2) K volume := ((f.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact T.triangle.isCompact_closedInterior
  have i₂ : IntegrableOn (fun x => (F x-m)^2) K volume := ((cfF.sub continuous_const).pow 2).continuousOn.integrableOn_compact T.triangle.isCompact_closedInterior
  have pt (x) : (f x-F x)^2 ≤ 2*((f x-m)^2+(F x-m)^2) := by
    nlinarith only [sq_nonneg ((f x-m)+(F x-m))]
  have cmp := integral_mono (((f.continuous.sub cfF).pow 2).continuousOn.integrableOn_compact T.triangle.isCompact_closedInterior)
    ((i₁.add i₂).const_mul 2) pt
  rw [integral_const_mul] at cmp
  simp only [Pi.add_apply] at cmp
  rw [integral_add i₁ i₂] at cmp
  have hf := T.smooth_mean_poincare f pcf
  have hdi : 0<d := by
    by_contra! bad
    have eq : d=0 := le_antisymm bad diam_nonneg
    have le := T.area_le_diam_sq_internal
    change V≤d^2/2 at le
    rw [eq] at le
    linarith
  have va : V≤d^2 := (T.area_le_diam_sq_internal).trans (by linarith [sq_nonneg d])
  have gp' : g i≤P := M.le_vertexPatchSum_of_incident gp i i 0 (mem_range_self 0)
  have upper : d⁻¹^2*(∫ x in K,(f x-F x)^2) ≤ (8+2*A*D)*P := by
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hdi)]
    apply cmp.trans
    have l₁ := hf.trans (mul_le_mul_of_nonneg_left gp' (by positivity))
    have l₂ := massb.trans (mul_le_mul_of_nonneg_left va (by positivity))
    exact (mul_le_mul_of_nonneg_left (add_le_add l₁ l₂) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  exact (add_le_add upper gr).trans_eq (by dsimp [C]; ring)

end SpaceTimeOptimality.Optimality
