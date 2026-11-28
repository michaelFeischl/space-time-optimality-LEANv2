module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBBulkContractionInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkingInternal

/-! Finite planar time/prism bulk marking specializes the scalar contraction. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- One pair of strict contraction constants works for every physical planar
space-time mesh and every finite bulk-valid marking set, including every tie. -/
theorem planeNVB_measuredBulkContraction_constants_internal
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1) (j : ℕ) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 ≤ a ∧ a < 1 ∧
      ∀ {Ω : Set NVBPlane} {r : ℕ} {I : PlaneNVBInitialV2 Ω r}
        {T : {t : ℝ // 0 < t}}
        (P : PlaneNVBSpaceTimeMeshV2 Ω r I T)
        (weight : P.BulkTagInternal → ℝ)
        (S : Finset P.BulkTagInternal),
        (∀ b, 0 ≤ weight b) → P.IsBulkMarkingInternal weight θ S →
        (1 + δ) *
          ((∑ i : Fin P.time.slabCount,
              (if Sum.inl i ∈ S then
                1 / (temporalSubdivisionCount ⟨j + 2, by omega⟩ : ℝ) ^ 2
               else 1) * weight (Sum.inl i)) +
           ∑ b : P.PrismTagInternal,
              (if Sum.inr b ∈ S then Real.sqrt (1 / 2 : ℝ) else 1) *
                weight (Sum.inr b)) ≤
          a * (∑ tag : P.BulkTagInternal, weight tag) := by
  classical
  obtain ⟨δ, a, hδ, ha0, ha1, hscalar⟩ :=
    planeNVB_bulkContraction_constants_internal θ hθ hθle j
  refine ⟨δ, a, hδ, ha0, ha1, ?_⟩
  intro Ω r I T P weight S hn hbulk
  let ct : ℝ := 1 / (temporalSubdivisionCount ⟨j + 2, by omega⟩ : ℝ) ^ 2
  let cx : ℝ := Real.sqrt (1 / 2 : ℝ)
  let tu : ℝ := ∑ i : Fin P.time.slabCount,
    if Sum.inl i ∈ S then 0 else weight (Sum.inl i)
  let tm : ℝ := ∑ i : Fin P.time.slabCount,
    if Sum.inl i ∈ S then weight (Sum.inl i) else 0
  let xu : ℝ := ∑ b : P.PrismTagInternal,
    if Sum.inr b ∈ S then 0 else weight (Sum.inr b)
  let xm : ℝ := ∑ b : P.PrismTagInternal,
    if Sum.inr b ∈ S then weight (Sum.inr b) else 0
  have htu : 0 ≤ tu := Finset.sum_nonneg fun i _ => by
    split_ifs with hi
    · exact le_refl _
    · exact hn _
  have htm : 0 ≤ tm := Finset.sum_nonneg fun i _ => by
    split_ifs with hi
    · exact hn _
    · exact le_refl _
  have hxu : 0 ≤ xu := Finset.sum_nonneg fun b _ => by
    split_ifs with hb
    · exact le_refl _
    · exact hn _
  have hxm : 0 ≤ xm := Finset.sum_nonneg fun b _ => by
    split_ifs with hb
    · exact hn _
    · exact le_refl _
  have htime : tu + tm = ∑ i : Fin P.time.slabCount, weight (Sum.inl i) := by
    dsimp [tu, tm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hspace : xu + xm = ∑ b : P.PrismTagInternal, weight (Sum.inr b) := by
    dsimp [xu, xm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> ring
  have hall : tu + xu + tm + xm = ∑ tag : P.BulkTagInternal, weight tag := by
    rw [Fintype.sum_sum_type]
    linarith [htime, hspace]
  have hmarked : tm + xm = ∑ tag ∈ S, weight tag := by
    have hmark : (∑ tag ∈ S, weight tag) =
        ∑ tag : P.BulkTagInternal, if tag ∈ S then weight tag else 0 := by
      rw [Finset.sum_ite_mem_eq]
    rw [hmark, Fintype.sum_sum_type]
  have hbulk' : θ * (tu + xu + tm + xm) ≤ tm + xm := by
    unfold PlaneNVBSpaceTimeMeshV2.IsBulkMarkingInternal at hbulk
    rwa [← hall, ← hmarked] at hbulk
  have htimeWeighted :
      (∑ i : Fin P.time.slabCount,
          (if Sum.inl i ∈ S then ct else 1) * weight (Sum.inl i)) =
        tu + ct * tm := by
    calc
      _ = ∑ i : Fin P.time.slabCount,
          ((if Sum.inl i ∈ S then 0 else weight (Sum.inl i)) +
            ct * (if Sum.inl i ∈ S then weight (Sum.inl i) else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = tu + ct * tm := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hspaceWeighted :
      (∑ b : P.PrismTagInternal,
          (if Sum.inr b ∈ S then cx else 1) * weight (Sum.inr b)) =
        xu + cx * xm := by
    calc
      _ = ∑ b : P.PrismTagInternal,
          ((if Sum.inr b ∈ S then 0 else weight (Sum.inr b)) +
            cx * (if Sum.inr b ∈ S then weight (Sum.inr b) else 0)) := by
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> ring
      _ = xu + cx * xm := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h := hscalar tu xu tm xm htu hxu htm hxm hbulk'
  change (1 + δ) * (tu + xu + ct * tm + cx * xm) ≤
    a * (tu + xu + tm + xm) at h
  calc
    _ = (1 + δ) * (tu + xu + ct * tm + cx * xm) := by
      dsimp [ct, cx] at htimeWeighted hspaceWeighted
      rw [htimeWeighted, hspaceWeighted]
      ring
    _ ≤ a * (tu + xu + tm + xm) := h
    _ = a * (∑ tag : P.BulkTagInternal, weight tag) := by rw [hall]

end SpaceTimeOptimality.Optimality
