module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationPhysicalMax
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMeshCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorOffsetCharacterization

/-! A source uniform floor has at most a constant multiple of the leaves of
any interval mesh satisfying reverse CFL on a contained time slab. -/

public section

open Classical

namespace SpaceTimeOptimality.Optimality

private theorem tree_width_sum (A : BinaryTree Unit) (t : SpatialInterval) :
    (((OneDimForestMesh.cells.leafPaths A).map t.dyadicDescendant).map (fun c => c.right-c.left)).sum=t.right-t.left := by
  induction A generalizing t with
  | nil => simp [OneDimForestMesh.cells.leafPaths,SpatialInterval.dyadicDescendant]
  | node _ L R hl hr =>
    have split (b : Bool) (ls : List (List Bool)) :
        (ls.map (b::·)).map t.dyadicDescendant=ls.map (t.midpointChild b).dyadicDescendant := by
      simp only [List.map_map]
      rfl
    simp only [OneDimForestMesh.cells.leafPaths,List.map_append,split,List.sum_append,hl,hr]
    rw [t.midpointChild_length,t.midpointChild_length]
    ring

theorem OneDimForestMesh.cells_sum_width_internal {domain : SpatialInterval} {roots : {n : ℕ // 0<n}}
    (M : OneDimForestMesh domain roots) :
    (∑ c∈M.cells.toFinset,(c.right-c.left))=domain.right-domain.left := by
  rw [List.sum_toFinset _ M.cells_nodup]
  change (((List.finRange roots.val).flatMap fun r => (OneDimForestMesh.cells.leafPaths (M.refinement r)).map
    (domain.uniformRoot roots r).dyadicDescendant).map (fun c => c.right-c.left)).sum=_
  let base := (domain.right-domain.left)/(roots.val:ℝ)
  have total (ls : List (Fin roots.val)) :
      ((ls.flatMap fun r => (OneDimForestMesh.cells.leafPaths (M.refinement r)).map
        (domain.uniformRoot roots r).dyadicDescendant).map (fun c => c.right-c.left)).sum=ls.length*base := by
    induction ls with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,tree_width_sum,SpatialInterval.uniformRoot_length,ih]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_comm ..
  rw [total,List.length_finRange]
  dsimp only [base]
  have hn : (roots.val:ℝ)≠0 := by exact_mod_cast roots.property.ne'
  rw [mul_comm,div_mul_cancel₀ _ hn]

/-- Firstness of the source uniform floor and the comparison mesh's width
bound give a cost constant depending only on the base generation and Cgrad. -/
theorem OneDimUniformFloor.mesh_cells_le_comparator_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ, ∀ (domain : SpatialInterval) (roots : {n : ℕ // 0<n}) (Cr : {c : ℝ // 0<c})
      (s : {t : ℝ // 0<t}) (M : OneDimForestMesh domain roots),
      (∀ c∈M.cells,(Metric.diam c.oneDimClosedCell)^2≤Cr.val*s.val) →
      (mesh domain roots gStar Cg Cr s).cells.length≤K*M.cells.length := by
  obtain ⟨K,hK⟩ := exists_nat_ge (2*Real.sqrt Cg.val)
  refine ⟨max (2^gStar) K,?_⟩
  intro domain roots Cr s M hmesh
  let off := offset domain roots gStar Cg Cr s
  have hmin := (qualifies_minimal_iff_eq_offset domain roots gStar Cg Cr s off).mpr rfl
  change (oneDimUniformGenerationMesh domain roots (gStar+off)).cells.length≤_
  rw [oneDimUniformGenerationMesh_cells_length]
  cases hq : off with
  | zero =>
    simp only [Nat.add_zero]
    calc
      _ = 2^gStar*roots.val := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul (le_max_left ..) M.rootCount_le_cells_length
  | succ q =>
    let L := ((domain.right-domain.left)/roots.val)/(2:ℝ)^(gStar+q+1)
    have hL : 0<L := by
      exact div_pos (div_pos (sub_pos.mpr domain.left_lt_right) (by exact_mod_cast roots.property)) (by positivity)
    have hfail := hmin.2 q (hq ▸ Nat.lt_succ_self q)
    change ¬ (((domain.right-domain.left)/roots.val)/(2:ℝ)^(gStar+q))^2≤Cr.val*s.val/Cg.val at hfail
    have hprev : ((domain.right-domain.left)/roots.val)/(2:ℝ)^(gStar+q)=2*L := by
      dsimp [L]
      rw [pow_succ]
      ring
    have hCg : 0<Cg.val := zero_lt_one.trans_le Cg.property
    have hmax := (div_lt_iff₀ hCg).mp (lt_of_not_ge hfail)
    rw [hprev] at hmax
    have hw (c : SpatialInterval) (hc : c∈M.cells) : c.right-c.left≤(K:ℝ)*L := by
      have hd := hmesh c hc
      rw [c.oneDimClosedCell_diam] at hd
      have hs : (c.right-c.left)^2≤(2*Real.sqrt Cg.val*L)^2 := by
        calc
          _ ≤ Cr.val*s.val := hd
          _ ≤ (2*L)^2*Cg.val := hmax.le
          _ = _ := by simp only [mul_pow,Real.sq_sqrt hCg.le]; ring
      exact (le_of_sq_le_sq hs (by positivity)).trans (mul_le_mul_of_nonneg_right hK hL.le)
    have hwidth := Finset.sum_le_sum (s:=M.cells.toFinset) (fun c hc => hw c (List.mem_toFinset.mp hc))
    rw [M.cells_sum_width_internal,Finset.sum_const,List.toFinset_card_of_nodup M.cells_nodup,nsmul_eq_mul] at hwidth
    have htotal : (↑roots.val*(2:ℝ)^(gStar+q+1))*L=domain.right-domain.left := by
      have hroot : (roots.val:ℝ)≠0 := by exact_mod_cast roots.property.ne'
      dsimp [L]
      field_simp
    have hnum : (roots.val:ℝ)*(2:ℝ)^(gStar+q+1)≤K*(M.cells.length:ℝ) := by
      apply (le_of_mul_le_mul_right _ hL)
      rw [htotal, mul_comm (K:ℝ) (M.cells.length:ℝ), mul_assoc]
      exact hwidth
    apply (Nat.mul_le_mul_right _ (le_max_right (2^gStar) K)) |>.trans'
    exact_mod_cast hnum

end SpaceTimeOptimality.Optimality
