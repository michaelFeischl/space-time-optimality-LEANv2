module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingTemporalPerturbationInternal
public import Mathlib.Algebra.BigOperators.Fin

/-! Sum the time-meet comparison. The two supplying partitions may
differ from interface to interface. Physical right cuts prevent double counting. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

variable {T : {t : ℝ // 0<t}} {A F Q : TimePartition T}

private theorem injection_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (i : ι → κ) (hi : Function.Injective i) (v : κ → ℝ) (hv : ∀ j,0≤v j) :
    (∑ j,v (i j))≤∑ l,v l := by
  rw [← Finset.sum_image (s:=Finset.univ) (f:=v) hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hv j)

private theorem meet_index_injective (i : Fin A.slabCount → Fin F.slabCount ⊕ Fin Q.slabCount)
    (same : ∀ j,Sum.elim (fun f : Fin F.slabCount => F.cut f.succ) (fun q : Fin Q.slabCount => Q.cut q.succ) (i j) = A.cut j.succ) :
    Function.Injective i := by
  intro j k h
  have e : A.cut j.succ=A.cut k.succ := (same j).symm.trans ((congrArg
    (Sum.elim (fun f : Fin F.slabCount => F.cut f.succ) (fun q : Fin Q.slabCount => Q.cut q.succ)) h).trans (same k))
  exact Fin.succ_injective _ (A.cut_strictMono.injective e)

/-- Separate maps choose the owner of each local score and the preceding
source slab paying for each interface. Both maps preserve the physical
right endpoint, including a zero outgoing jump at the terminal endpoint. -/
theorem temporalMeet_sum_le_internal
    (L J : Fin A.slabCount → ℝ) (LF JF : Fin F.slabCount → ℝ) (LQ JQ : Fin Q.slabCount → ℝ)
    (hLF : ∀ i,0≤LF i) (hLQ : ∀ i,0≤LQ i) (hJF : ∀ i,0≤JF i) (hJQ : ∀ i,0≤JQ i)
    (localOwner jumpOwner : Fin A.slabCount → Fin F.slabCount ⊕ Fin Q.slabCount)
    (sameLocal : ∀ i,Sum.elim (fun f : Fin F.slabCount => F.cut f.succ) (fun q : Fin Q.slabCount => Q.cut q.succ) (localOwner i)=A.cut i.succ)
    (sameJump : ∀ i,Sum.elim (fun f : Fin F.slabCount => F.cut f.succ) (fun q : Fin Q.slabCount => Q.cut q.succ) (jumpOwner i)=A.cut i.succ)
    (init initF initQ Cg ck : ℝ) (hF : 0≤initF) (hQ : 0≤initQ) (hg : 1≤Cg) (hk : 1≤ck)
    (hi : init≤initF+initQ)
    (hl : ∀ i,L i≤Sum.elim LF LQ (localOwner i))
    (hj : ∀ i,J i≤2*Cg*(ck*L i+Sum.elim JF JQ (jumpOwner i))) :
    init+(∑ i,L i)+(∑ i,J i) ≤
      (1+2*Cg*ck)*((initF+(∑ i,LF i)+(∑ i,JF i))+(initQ+(∑ i,LQ i)+(∑ i,JQ i))) := by
  classical
  have hls := (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hl i).trans
    (injection_sum localOwner (meet_index_injective localOwner sameLocal) (Sum.elim LF LQ) (fun z => by cases z <;> simp [hLF,hLQ]))
  have hjs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hj i
  have hrows := injection_sum jumpOwner (meet_index_injective jumpOwner sameJump) (Sum.elim JF JQ)
    (fun z => by cases z <;> simp [hJF,hJQ])
  rw [Fintype.sum_sum_type] at hls hrows
  change (∑ i,L i)≤(∑ i,LF i)+(∑ i,LQ i) at hls
  change _≤(∑ i,JF i)+(∑ i,JQ i) at hrows
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hjs
  let SX := initF+initQ
  let LX := (∑ i,LF i)+(∑ i,LQ i)
  let JX := (∑ i,JF i)+(∑ i,JQ i)
  have jpos : 0≤JX := add_nonneg (Finset.sum_nonneg (fun i _ => hJF i)) (Finset.sum_nonneg (fun i _ => hJQ i))
  have cg : 0≤2*Cg := by linarith
  have ck' : 0≤ck := by linarith
  have fac : 2*Cg≤1+2*Cg*ck := by nlinarith only [mul_nonneg cg (sub_nonneg.mpr hk)]
  have lhs : init+(∑ i,L i)+(∑ i,J i) ≤ SX+LX+2*Cg*(ck*LX+JX) :=
    add_le_add (add_le_add hi hls) (hjs.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hls ck') hrows) cg))
  have hsx : 0≤SX := add_nonneg hF hQ
  have prod := mul_nonneg (mul_nonneg cg ck') hsx
  have jcmp := mul_le_mul_of_nonneg_right fac jpos
  dsimp only [SX,LX,JX] at lhs prod jcmp
  linarith only [lhs,prod,jcmp]

end SpaceTimeOptimality.Optimality.TimePartition
