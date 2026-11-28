module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedSlabSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal

/-! The actual physical-time polynomial of a projected Radau slab solve,
with each coefficient in the active finite-element subspace and its
outgoing trace in the reduced subspace. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Change just the coefficient type to the actual FE subspace. -/
noncomputable def heatPhysicalProjectedSlabFELiftInternal (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    {S D : Submodule ℝ (SpatialH10 n Ω)} {x : SpatialH10 n Ω}
    {f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))}
    {P : PolynomialModule ℝ (SpatialH10 n Ω)} (h : HeatPhysicalProjectedSlabEquationInternal n Ω I i j S D x f P) : PolynomialModule ℝ S := by
  have hc := heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S P
    (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    (fun t ht => h.2.2.1 t ⟨ht.1,ht.2.le⟩)
  exact .ofCoeff ℝ {
    support := P.coeff.support
    toFun := fun m => ⟨P.coeff m,hc m⟩
    mem_support_toFun := by
      intro m
      rw [Finsupp.mem_support_iff]
      exact ⟨fun h e => h (congrArg (fun v : S => v.val) e),fun h e => h (Subtype.ext e)⟩ }

/-- The full physical polynomial and its nominal degree are preserved.
The right value is in the exact reduced outgoing space appearing in the
selected solver, including on the final slab. -/
theorem heatPhysicalProjectedSlabFELift_spec_internal (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    {S D : Submodule ℝ (SpatialH10 n Ω)} {x : SpatialH10 n Ω}
    {f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))}
    {P : PolynomialModule ℝ (SpatialH10 n Ω)} (h : HeatPhysicalProjectedSlabEquationInternal n Ω I i j S D x f P) :
    let W := heatPhysicalProjectedSlabFELiftInternal n Ω I i j h
    (∀ m,j+2<m → W.coeff m=0) ∧
    (∀ t : ℝ,(PolynomialModule.eval t W).val=PolynomialModule.eval t P) ∧
      (PolynomialModule.eval (I.cut i.succ) W).val∈D := by
  intro W
  have he : PolynomialModule.map ℝ S.subtype W=P := by
    apply PolynomialModule.coeff_injective
    ext m
    rfl
  have hv (t : ℝ) : (PolynomialModule.eval t W).val=PolynomialModule.eval t P := by
    rw [← he]
    exact (PolynomialModule.eval_map ℝ S.subtype W t).symm
  exact ⟨fun m hm => Subtype.ext (h.1 m hm),hv,(hv _).symm ▸ h.2.2.2.1⟩

end SpaceTimeOptimality.Optimality
