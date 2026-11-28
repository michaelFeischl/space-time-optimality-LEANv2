module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleInverseInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPairedFaceSumInternal

/-! Summation of the volume and two-sided face patch estimates on the
actual interval-forest incidence relation. -/

@[expose] public section

open Classical

namespace SpaceTimeOptimality.Optimality

/-- Degree-only transfer coefficient before taking the forest sum. -/
noncomputable def oneDimBubbleVolumeFactorInternal (p : ℕ) : ℝ :=
  max (Real.sqrt (heatTemporalInverseSquaredConstantInternal (p+2))) (1+oneDimBubbleMassConstantInternal p) /
    oneDimBubbleMassConstantInternal p

/-- Uniform coefficient for the total squared residual, counting both
incident appearances of every interior face. -/
noncomputable def oneDimBubbleForestSquaredConstantInternal (p : ℕ) : ℝ :=
  65*(2*(oneDimBubbleVolumeFactorInternal p)^2)+64

private theorem volume_sq (p : ℕ) (v z o : ℝ) (hv : 0≤v) (hz : 0≤z) (ho : 0≤o)
    (h : oneDimBubbleMassConstantInternal p*v≤Real.sqrt (heatTemporalInverseSquaredConstantInternal (p+2))*z+
      (1+oneDimBubbleMassConstantInternal p)*o) :
    v^2≤2*(oneDimBubbleVolumeFactorInternal p)^2*(z^2+o^2) := by
  let α := oneDimBubbleMassConstantInternal p
  let A := Real.sqrt (heatTemporalInverseSquaredConstantInternal (p+2))
  let B := max A (1+α)
  have h₁ : α*v≤B*(z+o) := h.trans ((add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hz)
    (mul_le_mul_of_nonneg_right (le_max_right ..) ho)).trans_eq (mul_add _ _ _).symm)
  have h₂ : v≤oneDimBubbleVolumeFactorInternal p*(z+o) := by
    change v≤(B/α)*(z+o)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (oneDimBubbleMassConstant_pos_internal p)).mpr ((mul_comm _ _).le.trans h₁)
  have hsum : (z+o)^2≤2*(z^2+o^2) := by nlinarith only [sq_nonneg (z-o)]
  have hsq := pow_le_pow_left₀ hv h₂ 2
  rw [mul_pow] at hsq
  exact hsq.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by ring))

/-- Finite patch summation using the true face-owner map. The physical
caller supplies the individual volume and jump inequalities. -/
theorem OneDimForestMesh.cellBubble_sum_of_local_internal {D : SpatialInterval} {roots : {n : ℕ // 0<n}}
    (M : OneDimForestMesh D roots) (p : ℕ)
    (v z o : M.cells.toFinset → ℝ) (J : M.interiorFaceCoordinates → ℝ)
    (hv : ∀ c,0≤v c) (hz : ∀ c,0≤z c) (ho : ∀ c,0≤o c)
    (hcell : ∀ c,oneDimBubbleMassConstantInternal p*v c≤Real.sqrt (heatTemporalInverseSquaredConstantInternal (p+2))*z c+
      (1+oneDimBubbleMassConstantInternal p)*o c)
    (hface : ∀ x : M.interiorFaceCoordinates,
      let s := M.interiorFaceOwnersInternal x
      Real.sqrt (max (s.1.val.right-s.1.val.left) (s.2.val.right-s.2.val.left))*|J x|≤
        2*((v s.1+z s.1)+(v s.2+z s.2))) :
    (∑ c,v c^2)+(∑ x : M.interiorFaceCoordinates,
      let s := M.interiorFaceOwnersInternal x
      ((s.1.val.right-s.1.val.left)+(s.2.val.right-s.2.val.left))*J x^2) ≤
      oneDimBubbleForestSquaredConstantInternal p*(∑ c,(z c^2+o c^2)) := by
  let A := 2*(oneDimBubbleVolumeFactorInternal p)^2
  let cost := fun c => v c^2+z c^2
  let h := fun c : M.cells.toFinset => c.val.right-c.val.left
  have hvol : (∑ c,v c^2)≤A*(∑ c,(z c^2+o c^2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => volume_sq p _ _ _ (hv c) (hz c) (ho c) (hcell c)
  have localFace (x : M.interiorFaceCoordinates) :
      let s := M.interiorFaceOwnersInternal x
      (h s.1+h s.2)*J x^2≤32*(cost s.1+cost s.2) := by
    intro s
    let H := max (h s.1) (h s.2)
    have h0 : 0≤H := (sub_nonneg.mpr s.1.val.left_lt_right.le).trans (le_max_left ..)
    have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg H) (abs_nonneg (J x))) (hface x) 2
    change (Real.sqrt H*|J x|)^2≤(2*((v s.1+z s.1)+(v s.2+z s.2)))^2 at hs
    rw [mul_pow,Real.sq_sqrt h0,sq_abs] at hs
    have hW : h s.1+h s.2≤2*H := by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)
    have hsum : ((v s.1+z s.1)+(v s.2+z s.2))^2≤4*(cost s.1+cost s.2) := by
      dsimp only [cost]
      nlinarith only [sq_nonneg ((v s.1+z s.1)-(v s.2+z s.2)),sq_nonneg (v s.1-z s.1),sq_nonneg (v s.2-z s.2)]
    apply (mul_le_mul_of_nonneg_right hW (sq_nonneg _)).trans
    rw [mul_assoc]
    nlinarith only [hs,hsum]
  have htot := Finset.sum_le_sum (s:=Finset.univ) fun x _ => localFace x
  rw [← Finset.mul_sum] at htot
  have howners := M.sum_owner_energies_le_internal cost (fun s => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpatch := htot.trans (mul_le_mul_of_nonneg_left howners (by norm_num : (0:ℝ)≤32))
  have hcost : (∑ c,cost c)=(∑ c,v c^2)+(∑ c,z c^2) := Finset.sum_add_distrib
  rw [hcost] at hpatch
  have h₁ : (∑ c,z c^2)≤∑ c,(z c^2+o c^2) := Finset.sum_le_sum fun c _ => le_add_of_nonneg_right (sq_nonneg _)
  apply (add_le_add (le_refl _) hpatch).trans
  change _≤(65*A+64)*(∑ c,(z c^2+o c^2))
  nlinarith only [hvol,h₁]

end SpaceTimeOptimality.Optimality
