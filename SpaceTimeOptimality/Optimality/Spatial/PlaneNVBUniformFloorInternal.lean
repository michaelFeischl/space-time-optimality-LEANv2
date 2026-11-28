module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorQualifies

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBDiameterDecayInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FullGeneration
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2ReverseAncestorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! The first conforming planar uniform spatial generation satisfying the
source's physical squared-diameter threshold, from a fixed starting generation. -/

@[expose] public section

open Set Metric Classical

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

variable {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)

noncomputable def totalLegEnergyInternal : ℝ := ∑ i,(a.val i).legEnergyInternal

theorem totalLegEnergy_nonneg_internal : 0≤a.totalLegEnergyInternal :=
  Finset.sum_nonneg (fun i _ => (a.val i).legEnergy_nonneg_internal)

theorem uniform_triangle_diam_le_internal (g : ℕ) (C : Set NVBPlane)
    (hC : C∈(PlaneNVBMeshV2.fullGeneration a g).val.cells) :
    diam C^2≤4*a.totalLegEnergyInternal/(2:ℝ)^g := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hC
  have depth := PlaneNVBRawForestMeshV2.fullGeneration_leaf_path_length a g z hz
  have root : (a.val z.root).legEnergyInternal≤a.totalLegEnergyInternal :=
    Finset.single_le_sum (fun i _ => (a.val i).legEnergy_nonneg_internal) (Finset.mem_univ z.root)
  have en := (a.val z.root).legEnergy_descendant_internal z.path
  change (a.nodeTriangle z).legEnergyInternal=_ at en
  rw [depth] at en
  refine (a.nodeTriangle z).legEnergy_diam_bounds_internal.2.trans ?_
  rw [en,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left root (by norm_num)) (by positivity)


theorem exists_uniformFloorQualifies_internal (gStar : ℕ) (d : ℝ) (hd : 0<d) :
    ∃ off,a.uniformFloorQualifiesInternal gStar d off := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*a.totalLegEnergyInternal/d) (by norm_num : (1:ℝ)<2)
  refine ⟨n,fun c hc => (a.uniform_triangle_diam_le_internal _ _ hc).trans ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hpow : (2:ℝ)^n≤2^(gStar+n) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ((div_lt_iff₀ hd).mp hn).le.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hpow hd.le)

noncomputable def uniformFloorOffsetInternal (gStar : ℕ) (d : {d : ℝ // 0<d}) : ℕ := by
  classical
  exact Nat.find (a.exists_uniformFloorQualifies_internal gStar d.val d.property)

/-- Least offset among actual conforming uniform generations meeting the
threshold. Taking d = CrCFL |I| / Cgrad gives the algorithm's floor G_I. -/
theorem uniformFloorOffset_spec_internal (gStar : ℕ) (d : {d : ℝ // 0<d}) :
    a.uniformFloorQualifiesInternal gStar d.val (a.uniformFloorOffsetInternal gStar d) ∧
      ∀ off,off<a.uniformFloorOffsetInternal gStar d → ¬a.uniformFloorQualifiesInternal gStar d.val off := by
  classical
  exact ⟨Nat.find_spec _,fun off h => Nat.find_min _ h⟩

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2
