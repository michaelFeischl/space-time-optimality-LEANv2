module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestSizeEnergyInternal

/-! When one allowed time subdivision tightens the diameter threshold,
the first qualifying uniform planar mesh advances at most five generations. -/

public section

open Set Metric

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

variable {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)

theorem uniformFloorOffset_le_of_qualifies_internal (gStar : ℕ) (d : {v : ℝ // 0<v})
    {k : ℕ} (hk : a.uniformFloorQualifiesInternal gStar d.val k) :
    a.uniformFloorOffsetInternal gStar d ≤ k :=
  le_of_not_gt fun h => (a.uniformFloorOffset_spec_internal gStar d).2 k h hk

theorem uniformFloorOffset_antitone_internal (gStar : ℕ) {d e : {v : ℝ // 0<v}} (h : d.val≤e.val) :
    a.uniformFloorOffsetInternal gStar e≤a.uniformFloorOffsetInternal gStar d :=
  a.uniformFloorOffset_le_of_qualifies_internal gStar e fun c hc =>
    ((a.uniformFloorOffset_spec_internal gStar d).1 c hc).trans h

private theorem uniform_leaf_energy (g k : ℕ) (d : ℝ)
    (hg : ∀ c∈(PlaneNVBMeshV2.fullGeneration a g).val.cells,diam c^2≤d) :
    ∀ z∈(PlaneNVBRawForestMeshV2.fullGeneration a (g+k)).leafNodes,
      (a.nodeTriangle z).legEnergyInternal≤2*d/(2:ℝ)^k := by
  induction k with
  | zero =>
    intro z hz
    have hc : (a.nodeTriangle z).triangle.closedInterior∈(PlaneNVBMeshV2.fullGeneration a g).val.cells :=
      List.mem_map.mpr ⟨z,hz,rfl⟩
    simpa using (a.nodeTriangle z).legEnergy_diam_bounds_internal.1.trans
      (mul_le_mul_of_nonneg_left (hg _ hc) (by norm_num : (0:ℝ)≤2))
  | succ k ih =>
    intro z hz
    obtain ⟨b,hb,s,rfl⟩ := (PlaneNVBRawForestMeshV2.mem_fullGeneration_succ_iff a (g+k) z).mp hz
    rw [a.nodeTriangle_child,TwoDimNVBTriangle.legEnergy_selectedChild_internal,pow_succ,← div_div]
    exact div_le_div_of_nonneg_right (ih b hb) (by norm_num)

/-- Uniform bound for the factor-four increase in inverse temporal length
allowed by the source's subdivision arity m = max(2,6-k), k ≥ 2. -/
theorem uniformFloorOffset_fourfold_internal (gStar : ℕ) (d e : {x : ℝ // 0<x})
    (h : d.val≤4*e.val) :
    a.uniformFloorOffsetInternal gStar e≤a.uniformFloorOffsetInternal gStar d+5 := by
  apply a.uniformFloorOffset_le_of_qualifies_internal
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  let n := a.uniformFloorOffsetInternal gStar d
  change z∈(PlaneNVBRawForestMeshV2.fullGeneration a (gStar+(n+5))).leafNodes at hz
  have hz' : z∈(PlaneNVBRawForestMeshV2.fullGeneration a ((gStar+n)+5)).leafNodes := by
    simpa only [Nat.add_assoc] using hz
  have he := a.uniform_leaf_energy (gStar+n) 5 d.val (a.uniformFloorOffset_spec_internal gStar d).1 z hz'
  norm_num at he
  exact (a.nodeTriangle z).legEnergy_diam_bounds_internal.2.trans (by linarith only [he,h])

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2
