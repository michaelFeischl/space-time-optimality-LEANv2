module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPrismEndpointEnergyInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Weighted endpoint energies on arbitrary actual fine slabs inside one
coarse time slab. No restriction on the number of subdivision levels. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {tEnd : {t : ℝ // 0 < t}}

/-- The ordinary L² energies on any selection of disjoint descendant
slabs are bounded by the old energy. -/
theorem TimePartition.restriction_sq_sum_le_internal (P U : TimePartition tEnd)
    (i : Fin P.slabCount) (S : Finset (Fin U.slabCount)) (hI : ∀ j : S, U.slab j.val ⊆ P.slab i)
    (g : Lp Z 2 (volume.restrict (P.slab i))) :
    let ends := fun j : S => (Ioc_subset_Ioc_iff (U.cut_strictMono j.val.castSucc_lt_succ)).mp (hI j)
    (∑ j : S, ‖heatIocL2RestrictionInternal (ends j).2 (ends j).1 g‖^2) ≤ ‖g‖^2 := by
  classical
  intro ends
  let f := fun t : ℝ => ‖g t‖^2
  have hi : IntegrableOn f (P.slab i) volume := (Lp.memLp g).integrable_norm_pow (by decide)
  let X := fun j : S => U.slab j.val
  have hnorm {a b : ℝ} (v : Lp Z 2 (volume.restrict (Ioc a b))) :
      ‖v‖^2 = ∫ t in Ioc a b, ‖v t‖^2 := by
    rw [← real_inner_self_eq_norm_sq v,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have he (j : S) : ‖heatIocL2RestrictionInternal (ends j).2 (ends j).1 g‖^2 = ∫ t in X j, f t := by
    rw [hnorm]
    exact integral_congr_ae ((heatIocL2RestrictionInternal_ae (ends j).2 (ends j).1 g).mono
      (fun t ht => congrArg (fun z : Z => ‖z‖^2) ht))
  have hd : Set.Pairwise (↑(Finset.univ : Finset S)) (fun j l : S => Disjoint (X j) (X l)) := by
    intro j _ l _ hjl
    exact U.slabs_disjoint _ _ (fun h => hjl (Subtype.ext h))
  have hunion : (⋃ j ∈ (Finset.univ : Finset S), X j) ⊆ P.slab i := by
    intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    obtain ⟨_,hm⟩ := mem_iUnion.mp hj
    exact hI j hm
  calc
    _ = ∑ j : S, ∫ t in X j, f t := Finset.sum_congr rfl (fun j _ => he j)
    _ = ∫ t in ⋃ j ∈ (Finset.univ : Finset S), X j, f t :=
      (integral_biUnion_finset (s := X) Finset.univ (fun j _ => measurableSet_Ioc)
        hd (fun j _ => hi.mono_set (hI j))).symm
    _ ≤ ∫ t in P.slab i, f t := setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hunion)
    _ = _ := (hnorm g).symm

private theorem weighted_child_bound {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (hcd : c < d) (k : ℕ)
    {s S h H : ℝ} (hf : s ≤ h) (hh : h ≤ H) (hfinal : S ≤ H) (hint : d ≠ b → S ≤ h)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    let R := heatIocL2RestrictionInternal (Z := Z) hac hdb
    let E := heatEndpointComplementProjection Z a b (hac.trans_lt (hcd.trans_le hdb)) k
    let E' := heatEndpointComplementProjection Z c d hcd k
    s*‖R g‖^2+(S-s)*‖E' (R g)‖^2 ≤ h*‖R g‖^2+(H-h)*‖R (E g)‖^2 := by
  by_cases he : d = b
  · subst d
    exact heatEndpoint_weighted_finalChild_le_internal hac hcd k hf hfinal hh g
  · intro R E E'
    exact (heatEndpoint_weighted_interior_le_internal hcd k hf (hint he) (R g)).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _)))

/-- For arbitrary nested slabs the final child uses the old reduced weight.
Every other child uses the old fine weight. The geometric coefficients can
include any nonnegative reduction factor on the squared energy. -/
theorem TimePartition.weightedEndpointEnergy_descendant_slabs_le_internal
    (P U : TimePartition tEnd) (i : Fin P.slabCount) (S : Finset (Fin U.slabCount))
    (hI : ∀ j : S, U.slab j.val ⊆ P.slab i) (k : ℕ) (u V : S → ℝ)
    (h H ρ : ℝ) (hp : 0 ≤ h) (hh : h ≤ H) (hρ : 0 ≤ ρ)
    (hu : ∀ j, u j ≤ ρ*h) (hv : ∀ j, V j ≤ ρ*H)
    (hint : ∀ j : S, U.cut j.val.succ ≠ P.cut i.succ → V j ≤ ρ*h)
    (g : Lp Z 2 (volume.restrict (P.slab i))) :
    let ends := fun j : S => (Ioc_subset_Ioc_iff (U.cut_strictMono j.val.castSucc_lt_succ)).mp (hI j)
    let R := fun j : S => heatIocL2RestrictionInternal (Z := Z) (ends j).2 (ends j).1
    (∑ j : S, U.weightedEndpointEnergyInternal j.val k (u j) (V j) (R j g)) ≤
      ρ*P.weightedEndpointEnergyInternal i k h H g := by
  intro ends R
  let E := P.endpointComplementProjection i k Z
  have hscaled := mul_le_mul_of_nonneg_left hh hρ
  have hl (j : S) := weighted_child_bound (ends j).2 (ends j).1 (U.cut_strictMono j.val.castSucc_lt_succ) k
    (hu j) hscaled (hv j) (hint j) g
  calc
    _ ≤ ∑ j : S, (ρ*h*‖R j g‖^2 + (ρ*H-ρ*h)*‖R j (E g)‖^2) :=
      Finset.sum_le_sum fun j _ => hl j
    _ ≤ ρ*h*‖g‖^2+(ρ*H-ρ*h)*‖E g‖^2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (P.restriction_sq_sum_le_internal U i S hI g) (mul_nonneg hρ hp))
        (mul_le_mul_of_nonneg_left (P.restriction_sq_sum_le_internal U i S hI (E g)) (sub_nonneg.mpr hscaled))
    _ = _ := by
      change _ = ρ*(h*‖g‖^2+(H-h)*‖E g‖^2)
      ring

end SpaceTimeOptimality.Optimality
