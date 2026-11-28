module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFullSlabIndicator

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECollectiveSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeIndicatorInternal

/-! The complete literal estimator of an arbitrary source slab trial,
with temporal defect, original data oscillation and every spatial prism. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem aggregate {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (hc : ∀ i,0≤c i)
    (h : ∀ i,|Real.sqrt (a i)-Real.sqrt (b i)|≤Real.sqrt (c i)) :
    |Real.sqrt (∑ i,a i)-Real.sqrt (∑ i,b i)|≤Real.sqrt (∑ i,c i) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (a i))
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (b i))
  have hnx : ‖x‖=Real.sqrt (∑ i,a i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [x,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ha _)]
  have hny : ‖y‖=Real.sqrt (∑ i,b i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [y,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hb _)]
  rw [← hnx,← hny]
  apply (abs_norm_sub_norm_le x y).trans
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hc i))]
  apply Finset.sum_le_sum
  intro i _
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa only [PiLp.sub_apply,x,y,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hc i)] using hi


variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I₀ I : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ I)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (i : Fin I.slabCount)
    (B D : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f)

/-- Exact temporal-plus-spatial expansion of the literal squared slab indicator. -/
theorem planeNVBFEFullSlabIndicatorSq_eq_internal :
    (planeNVBFEFullSlabIndicatorSqInternal I₀ I j hI M p i B f hf).val =
      (planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf).val +
        (planeNVBFECollectiveSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i B f).val := rfl

/-- The actual computed-solution slab estimator is the same literal
formula specialized to its true FE lift. -/
theorem planeNVBFEFullSlabIndicatorSq_selected_internal
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩)) :
    planeNVBFEFullSlabIndicatorSqInternal I₀ I j hI M p i
      ⟨planeNVBProjectedTimeFELiftInternal I M j p x hx f i,
        planeNVBProjectedTimeFELift_mem_slabTrial_internal I M p i j x hx f⟩ f hf =
      (planeNVB_solvedTemporalIndicators_existsUnique_internal I₀ I j hI M p x hx f hf).choose.2 i +
      ∑ n : Fin (M i).val.leafNodes.length,planeNVBSpatialIndicatorSqInternal I M j p x hx f i n := by
  unfold planeNVBFEFullSlabIndicatorSqInternal
  rw [planeNVBFETimeIndicatorSq_selected_internal I₀ I j hI M p i f hf x hx,
    planeNVBFECollectiveSpatialIndicatorSq_selected_internal I M p i f j x hx]

/-- Temporal and spatial perturbation combine without a factor loss.
The spatial zero-load quantity is explicit and still requires its inverse bound. -/
theorem planeNVBFEFullSlabIndicator_channelPerturbation_internal :
    let U := planeNVBFETimeAmbientPolynomialInternal I j M p i B
    let V := planeNVBFETimeAmbientPolynomialInternal I j M p i D
    let G := heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ)
      (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (U-V))
    let Ct := Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1))
    |Real.sqrt (planeNVBFEFullSlabIndicatorSqInternal I₀ I j hI M p i B f hf).val -
      Real.sqrt (planeNVBFEFullSlabIndicatorSqInternal I₀ I j hI M p i D f hf).val| ≤
      Real.sqrt ((Ct*‖G‖)^2+
        (planeNVBFECollectiveSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i (B-D) 0).val) := by
  intro U V G Ct
  let a : Bool → ℝ := fun b => if b then
    (planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf).val else
    (planeNVBFECollectiveSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i B f).val
  let b : Bool → ℝ := fun b => if b then
    (planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i D f hf).val else
    (planeNVBFECollectiveSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i D f).val
  let c : Bool → ℝ := fun b => if b then (Ct*‖G‖)^2 else
    (planeNVBFECollectiveSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i (B-D) 0).val
  have ha (s) : 0≤a s := by cases s <;> exact NNReal.coe_nonneg _
  have hb (s) : 0≤b s := by cases s <;> exact NNReal.coe_nonneg _
  have hc (s) : 0≤c s := by
    cases s
    · exact NNReal.coe_nonneg _
    · exact sq_nonneg _
  have each (s) : |Real.sqrt (a s)-Real.sqrt (b s)|≤Real.sqrt (c s) := by
    cases s
    · exact planeNVBFECollectiveSpatialIndicator_reverseTriangle_internal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i B D f
    · have ht := planeNVBFETimeIndicator_perturbation_internal I₀ I j hI M p i B D f hf
      change _ ≤ Ct*‖G‖ at ht
      change _ ≤ Real.sqrt ((Ct*‖G‖)^2)
      rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      exact ht
  have h := aggregate a b c ha hb hc each
  simpa only [Fintype.sum_bool,a,b,c,Bool.false_eq_true,ite_false,ite_true,
    planeNVBFEFullSlabIndicatorSq_eq_internal] using h

end SpaceTimeOptimality.Optimality
