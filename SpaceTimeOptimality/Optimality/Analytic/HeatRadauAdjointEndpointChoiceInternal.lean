module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointEndpointPhysicalInternal

/-! A common scalar endpoint function on identical physical intervals of
different partitions, needed for nesting of the alternate test spaces. -/

@[expose] public section

open MeasureTheory Polynomial Set

namespace SpaceTimeOptimality.Optimality

/-- A single stability constant chosen before the physical interval. -/
noncomputable def heatRadauAdjointEndpointBoundInternal (k : {j : ℕ // 2≤j}) : ℝ :=
  (heatRadauAdjointEndpoint_physical_L2_internal k).choose

/-- The bound shared by all slabs is positive. -/
theorem heatRadauAdjointEndpointBoundInternal_pos (k : {j : ℕ // 2≤j}) :
    0<heatRadauAdjointEndpointBoundInternal k :=
  (heatRadauAdjointEndpoint_physical_L2_internal k).choose_spec.1

/-- All conditions on the local test depend only on the degree and the two cuts. -/
structure HeatRadauAdjointEndpointOnIntervalInternal (k : {j : ℕ // 2≤j}) (a b : ℝ) where
  value : ℝ → ℝ
  memLp : MemLp value 2 (volume.restrict (Ioc a b))
  polynomialOnChild (l : Fin (temporalSubdivisionCount k)) :
    let cut (j : ℕ) := a+(j:ℝ)/(temporalSubdivisionCount k:ℝ)*(b-a)
    ∃ q : ℝ[X], q.natDegree≤k.val-2 ∧ ∀ t∈Ioc (cut l.val) (cut (l.val+1)), value t=q.eval t
  moment (p : ℝ[X]) (hp : p.natDegree≤k.val) :
    (∫ t in a..b, p.eval t*value t)=(b-a)/(k.val:ℝ)^2*p.eval b
  outgoing : value b=1
  norm_le : ‖memLp.toLp value‖≤heatRadauAdjointEndpointBoundInternal k*Real.sqrt (b-a)

theorem heatRadauAdjointEndpointOnInterval_nonempty_internal (k : {j : ℕ // 2≤j}) {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (i : Fin P.slabCount) :
    Nonempty (HeatRadauAdjointEndpointOnIntervalInternal k (P.cut i.castSucc) (P.cut i.succ)) := by
  obtain ⟨Φ,hΦ,hq,hm,he,hn⟩ := (heatRadauAdjointEndpoint_physical_L2_internal k).choose_spec.2 P i
  exact ⟨⟨Φ,hΦ,hq,hm,he,hn⟩⟩

/-- The chosen representer uses a type indexed only by the endpoints and degree. -/
noncomputable def TimePartition.radauAdjointEndpointInternal {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (i : Fin P.slabCount) (k : {j : ℕ // 2≤j}) :
    HeatRadauAdjointEndpointOnIntervalInternal k (P.cut i.castSucc) (P.cut i.succ) :=
  Classical.choice (heatRadauAdjointEndpointOnInterval_nonempty_internal k P i)

/-- Two occurrences of the same physical interval get exactly the same scalar
function, including its chosen pointwise traces. -/
theorem TimePartition.radauAdjointEndpoint_eq_of_cuts_internal
    {T U : {t : ℝ // 0<t}} (P : TimePartition T) (Q : TimePartition U)
    (i : Fin P.slabCount) (j : Fin Q.slabCount) (k : {n : ℕ // 2≤n})
    (ha : P.cut i.castSucc=Q.cut j.castSucc) (hb : P.cut i.succ=Q.cut j.succ) :
    (P.radauAdjointEndpointInternal i k).value=(Q.radauAdjointEndpointInternal j k).value := by
  unfold TimePartition.radauAdjointEndpointInternal
  generalize_proofs h₁ h₂
  revert h₁ h₂
  rw [ha,hb]
  intros
  rfl

end SpaceTimeOptimality.Optimality
