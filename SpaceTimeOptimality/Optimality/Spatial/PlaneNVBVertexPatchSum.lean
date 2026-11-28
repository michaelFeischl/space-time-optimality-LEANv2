module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBIncidentCellCount

/-! Summation of physical energies over the three vertex stars of each leaf. -/

public section

open Set MeasureTheory Metric TopologicalSpace Classical

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

private noncomputable abbrev B (i : Fin M.val.leafNodes.length) := a.nodeTriangle (M.val.leafNodes.get i)

/-- Sum of the energies of those cells sharing each vertex with a given leaf;
cells sharing multiple vertices enter once for each shared vertex. -/
noncomputable def vertexPatchSum (g : Fin M.val.leafNodes.length → ℝ) (i : Fin M.val.leafNodes.length) : ℝ := by
  classical
  exact ∑ j : Fin 3, ∑ k : {k : Fin M.val.leafNodes.length // (B M i).triangle.points j ∈ range (B M k).triangle.points},g k.val

theorem vertexStar_sum_le_patch {g : Fin M.val.leafNodes.length → ℝ} (hg : ∀ i, 0 ≤ g i)
    (i : Fin M.val.leafNodes.length) (j : Fin 3) :
    let z := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.points j
    (∑ k : {k : Fin M.val.leafNodes.length // z ∈ range (a.nodeTriangle (M.val.leafNodes.get k)).triangle.points},g k.val)
      ≤ M.vertexPatchSum g i := by
  classical
  intro z
  let h (b : Fin 3) := ∑ k : {k : Fin M.val.leafNodes.length // (B M i).triangle.points b ∈ range (B M k).triangle.points}, g k.val
  change h j ≤ ∑ b,h b
  exact Finset.single_le_sum (f:=h) (fun b _ => Finset.sum_nonneg fun (k : {k : Fin M.val.leafNodes.length // (B M i).triangle.points b ∈ range (B M k).triangle.points}) _ => hg k.val) (Finset.mem_univ j)

theorem vertexPatchSum_nonneg {g : Fin M.val.leafNodes.length → ℝ} (hg : ∀ i, 0 ≤ g i)
    (i : Fin M.val.leafNodes.length) : 0 ≤ M.vertexPatchSum g i := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg _

theorem le_vertexPatchSum_of_incident {g : Fin M.val.leafNodes.length → ℝ} (hg : ∀ i, 0≤ g i)
    (i k : Fin M.val.leafNodes.length) (j : Fin 3)
    (incident : (a.nodeTriangle (M.val.leafNodes.get i)).triangle.points j ∈ range (a.nodeTriangle (M.val.leafNodes.get k)).triangle.points) : g k ≤ M.vertexPatchSum g i := by
  classical
  exact (Finset.single_le_sum (fun u _ => hg u.val) (Finset.mem_univ (⟨k,incident⟩ :
    {n : Fin M.val.leafNodes.length // (B M i).triangle.points j ∈ range (B M n).triangle.points}))).trans
      (M.vertexStar_sum_le_patch hg i j)

/-- A physical energy enters all vertex patches with multiplicity at most
three times the shape bound times the unit disk area. -/
theorem sum_vertexPatchSum_le {σ : ℝ} (hs : 0 < σ)
    (shape : ∀ i : Fin M.val.leafNodes.length, let K := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
      diam K^2 ≤ σ*volume.real K) (g : Fin M.val.leafNodes.length → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ i,M.vertexPatchSum g i ≤ (3 * (σ * volume.real (closedBall (0:NVBPlane) 1))) * ∑ i,g i := by
  classical
  let I := Fin M.val.leafNodes.length
  let v (i : I) := (B M i).triangle.points
  let S (z : NVBPlane) := {k : I // z ∈ range (v k)}
  let t (z : NVBPlane) (k : I) : ℝ := if z∈range (v k) then 1 else 0
  let n (i k : I) := ∑ j : Fin 3,t (v i j) k
  have expand (z : NVBPlane) (f : I → ℝ) : (∑ k : S z,f k.val)=∑ k,t z k * f k := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => z ∈ range (v k)) (by simp) f,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : z ∈ range (v k)
    · simp only [t, h, ↓reduceIte, one_mul]
    · simp only [t, h, ↓reduceIte, zero_mul]
  have nodes (z : NVBPlane) (i : I) : t z i = ∑ j : Fin 3, if z=v i j then (1:ℝ) else 0 := by
    by_cases mem : z ∈ range (v i)
    · obtain ⟨j,rfl⟩ := mem
      simp [t,(B M i).triangle.independent.injective.eq_iff,v]
    · rw [show t z i=0 from ite_eq_right mem]
      symm
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun eq => mem ⟨j,eq.symm⟩)
  have sym (i k : I) : n i k=n k i := by
    dsimp only [n]
    simp_rw [nodes]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : v i d = v k j
    · simp only [h, ↓reduceIte]
    · simp only [h, Ne.symm h, ↓reduceIte]
  have cap (z : NVBPlane) : (∑ i,t z i) ≤ σ*volume.real (closedBall (0:NVBPlane) 1) := by
    have eq := expand z (fun _ => (1:ℝ))
    simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
    rw [←eq, ←Nat.card_eq_fintype_card]
    have inc (k : S z) : z ∈ (B M k.val).triangle.closedInterior := by
      obtain ⟨j,hj⟩ := k.property
      exact (congrArg (fun x : NVBPlane => x ∈ (B M k.val).triangle.closedInterior) hj).mp ((B M k.val).triangle.point_mem_closedInterior j)
    have h := Nat.card_le_card_of_injective (fun k : S z => (⟨k.val,inc k⟩ :
      {i : I // z ∈ (B M i).triangle.closedInterior})) (fun _ _ eq => Subtype.ext (congrArg (fun k : {i : I // z ∈ (B M i).triangle.closedInterior} => k.val) eq))
    exact (show (Nat.card (S z):ℝ) ≤ _ by exact_mod_cast h).trans (M.incident_count_le hs shape z)
  have row (i : I) : ∑ k,n i k ≤ 3*(σ*volume.real (closedBall (0:NVBPlane) 1)) := by
    dsimp only [n]
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin 3) _ => cap (v i j))
  have patch (i : I) : M.vertexPatchSum g i = ∑ k,n i k*g k := by
    change (∑ j : Fin 3, ∑ k : S (v i j),g k.val) = _
    simp_rw [expand,show ∀ k,n i k*g k=∑ j,t (v i j) k*g k from fun _ => Finset.sum_mul ..]
    exact Finset.sum_comm
  simp_rw [patch]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hg k)
  exact (Finset.sum_congr rfl (fun i _ => sym i k)).le.trans (row k)

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
