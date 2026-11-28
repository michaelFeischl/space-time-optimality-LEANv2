module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalLinearityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalPairingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabGluingInternal

/-! The conforming alternate test subspace of the global Bochner L² fiber.
Membership records an ordinary spatially constrained test polynomial on
every physical slab and its actual alternate Radau image. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (j : ℕ) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S Sred : Fin P.slabCount → Submodule ℝ E)

/-- The ordinary polynomial constraints on a slab, including the outgoing
reduced-space condition, form a real linear subspace. -/
def TimePartition.radauAdjointTestPolynomialSpaceInternal (i : Fin P.slabCount) :
    Submodule ℝ (PolynomialModule ℝ E) where
  carrier := {ψ | (∀ n, j+1<n → ψ.coeff n=0) ∧
    (∀ t∈P.slab i, PolynomialModule.eval t ψ∈S i) ∧ PolynomialModule.eval (P.cut i.succ) ψ∈Sred i}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,hs,hr⟩ ⟨hg,ht,hu⟩
    refine ⟨fun n hn => ?_,fun t hi => ?_,?_⟩
    · change f.coeff n+g.coeff n=0
      rw [hf n hn,hg n hn,zero_add]
    · rw [map_add]; exact (S i).add_mem (hs t hi) (ht t hi)
    · rw [map_add]; exact (Sred i).add_mem hr hu
  smul_mem' := by
    rintro r f ⟨hf,hs,hr⟩
    refine ⟨fun n hn => ?_,fun t hi => ?_,?_⟩
    · change r • f.coeff n=0
      rw [hf n hn,smul_zero]
    · rw [map_smul]; exact (S i).smul_mem r (hs t hi)
    · rw [map_smul]; exact (Sred i).smul_mem r hr

theorem TimePartition.radauAdjoint_slab_measure_le_global_internal (i : Fin P.slabCount) : volume.restrict (P.slab i)≤volume.restrict (Ioo 0 T.val) := by
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
  exact heatTimeSlabMeasure_le_global_internal T P i

/-- The common global Hilbert ambient space contains the alternate test
subspace, with physical slab images and completely independent slab inputs. -/
noncomputable def TimePartition.radauAdjointTestSpaceInternal :
    Submodule ℝ (Lp E 2 (volume.restrict (Ioo 0 T.val))) where
  carrier := {z | ∀ i : Fin P.slabCount, ∃ ψ∈P.radauAdjointTestPolynomialSpaceInternal j S Sred i,
    (z : ℝ → E) =ᵐ[volume.restrict (P.slab i)] P.radauAdjointLocalInternal i j ψ}
  zero_mem' := by
    intro i
    refine ⟨0,(P.radauAdjointTestPolynomialSpaceInternal j S Sred i).zero_mem,?_⟩
    have h := (P.radauAdjointLinearInternal (E:=E) i j).map_zero
    change P.radauAdjointLocalInternal i j (0 : PolynomialModule ℝ E)=0 at h
    rw [h]
    exact ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (Lp.coeFn_zero ..)
  add_mem' := by
    intro z v hz hv i
    obtain ⟨ψ,hψ,h⟩ := hz i
    obtain ⟨χ,hχ,g⟩ := hv i
    refine ⟨ψ+χ,(P.radauAdjointTestPolynomialSpaceInternal j S Sred i).add_mem hψ hχ,?_⟩
    have he := (P.radauAdjointLinearInternal (E:=E) i j).map_add ψ χ
    change P.radauAdjointLocalInternal i j (ψ+χ)=P.radauAdjointLocalInternal i j ψ+P.radauAdjointLocalInternal i j χ at he
    rw [he]
    exact Filter.EventuallyEq.trans (ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (Lp.coeFn_add z v)) (h.add g)
  smul_mem' := by
    intro r z hz i
    obtain ⟨ψ,hψ,h⟩ := hz i
    refine ⟨r • ψ,(P.radauAdjointTestPolynomialSpaceInternal j S Sred i).smul_mem r hψ,?_⟩
    have he := (P.radauAdjointLinearInternal (E:=E) i j).map_smul r ψ
    change P.radauAdjointLocalInternal i j (r • ψ)=r • P.radauAdjointLocalInternal i j ψ at he
    rw [he]
    exact Filter.EventuallyEq.trans (ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (Lp.coeFn_smul r z)) (h.const_smul r)

/-- Any family of genuine ordinary test polynomials produces a unique global
alternate class. This glues the actual local L² classes in the common ambient. -/
theorem TimePartition.radauAdjointTestSpace_glue_internal
    (ψ : (i : Fin P.slabCount) → P.radauAdjointTestPolynomialSpaceInternal j S Sred i) :
    ∃! z : Lp E 2 (volume.restrict (Ioo 0 T.val)),
      (∀ i, (z : ℝ → E) =ᵐ[volume.restrict (P.slab i)] P.radauAdjointLocalInternal i j (ψ i).val) ∧
      z∈P.radauAdjointTestSpaceInternal j S Sred := by
  let f (i) := P.radauAdjointLocalInternal i j (ψ i).val
  have hm (i) : MemLp (f i) 2 (volume.restrict (P.slab i)) := P.radauAdjointLocal_memLp_internal i j (ψ i).val
  obtain ⟨z,hz,huniq⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T P (fun i => (hm i).toLp (f i))
  have he (i) : (z : ℝ → E) =ᵐ[volume.restrict (P.slab i)] f i := (MemLp.toLp_eq_toLp_iff ..).mp (hz i)
  refine ⟨z,⟨he,fun i => ⟨(ψ i).val,(ψ i).property,he i⟩⟩,?_⟩
  intro v hv
  exact huniq v (fun i => (MemLp.toLp_eq_toLp_iff ..).mpr (hv.1 i))

end SpaceTimeOptimality.Optimality
