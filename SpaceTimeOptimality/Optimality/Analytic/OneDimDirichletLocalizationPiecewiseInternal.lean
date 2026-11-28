module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestSpatialEnergyPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10IntervalCoordinatesInternal
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Piecewise polynomial derivative fields in the physical real
coordinate of a finite interval forest. -/

public section

open MeasureTheory Set Polynomial Classical
open scoped BigOperators

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)

/-- Almost-everywhere assertions on a physical closed Euclidean cell
are exactly those in the real open coordinate interval. -/
theorem SpatialInterval.dirichletCell_ae_coordinate_iff_internal (c : SpatialInterval) (P : X₁→Prop) :
    (∀ᵐ y ∂(volume.restrict c.oneDimClosedCell),P y) ↔
      ∀ᵐ t ∂(volume.restrict (Ioo c.left c.right)),P (EuclideanSpace.single 0 t) := by
  let e : ℝ ≃ᵐ X₁ := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 ((Fin 1)→ℝ))
  have he : ⇑e=(fun t : ℝ => (EuclideanSpace.single 0 t : X₁)) := by
    funext t
    ext i
    fin_cases i
    rfl
  have hmap := c.coordinate_measurePreserving_internal.map_eq
  rw [← he] at hmap
  have ho : volume.restrict (c.openDomain : Set X₁)=volume.restrict c.oneDimClosedCell :=
    Measure.restrict_congr_set (oneDimFE_openCell_ae_eq_closedCell c)
  rw [← ho,← hmap,← e.map_ae,he]
  rfl

variable {domain : SpatialInterval} {roots : {m : ℕ // 0 < m}} (M : OneDimForestMesh domain roots)

/-- Partition of the actual real-coordinate domain integrals, up to the
finite collection of shared endpoints. -/
theorem OneDimForestMesh.sum_realCellIntegral_internal (g : ℝ→ℝ) (hg : IntegrableOn g (Ioo domain.left domain.right)) :
    (∑ c : M.cells.toFinset,∫ t in Ioo c.val.left c.val.right,g t)=∫ t in Ioo domain.left domain.right,g t := by
  let A := M.cells.toFinset
  let O (c : SpatialInterval) := Ioo c.left c.right
  have he : (⋃ c∈A,Icc c.left c.right)=Icc domain.left domain.right := by
    ext t
    rw [M.cells_cover_iff t]
    simp only [Set.mem_iUnion,exists_prop,A,List.mem_toFinset]
  have hu := ae_eq_set_biUnion (μ:=volume) (s:=(A : Set SpatialInterval)) A.countable_toSet
    (t:=O) (t':=fun c => Icc c.left c.right) (fun _ _ => Ioo_ae_eq_Icc)
  change (⋃ c∈A,O c)=ᵐ[volume](⋃ c∈A,Icc c.left c.right) at hu
  rw [he] at hu
  have hsub (c) (hc : c∈A) : O c⊆Ioo domain.left domain.right := by
    obtain ⟨hl,hr⟩ := M.cell_inside c (List.mem_toFinset.mp hc)
    exact Ioo_subset_Ioo hl hr
  have hd : Set.Pairwise (↑A) (fun c s => Disjoint (O c) (O s)) := by
    intro c hc s hs hcs
    exact Set.disjoint_left.mpr fun t h1 h2 => M.cells_interior_disjoint c s (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hs) hcs t h1 h2
  have h := integral_biUnion_finset A (s:=O) (fun _ _ => measurableSet_Ioo) hd (fun c hc => hg.mono_set (hsub c hc))
  rw [Finset.sum_coe_sort A (fun c => ∫ t in O c,g t)]
  exact h.symm.trans (setIntegral_congr_set (hu.trans Ioo_ae_eq_Icc.symm))

/-- Assemble arbitrary polynomial data on the open leaves. The global
L² class agrees with each input polynomial almost everywhere on that cell. -/
theorem OneDimForestMesh.exists_piecewisePolynomialLp_internal (q : M.cells.toFinset → ℝ[X]) :
    ∃ g : Lp ℝ 2 (volume.restrict (Ioo domain.left domain.right)),
      ∀ c : M.cells.toFinset,⇑g =ᵐ[volume.restrict (Ioo c.val.left c.val.right)] (q c).eval := by
  let O (c : M.cells.toFinset) := Ioo c.val.left c.val.right
  let z (c : M.cells.toFinset) := (O c).indicator (q c).eval
  let v (t : ℝ) := ∑ c,z c t
  have hterm (c : M.cells.toFinset) : MemLp (z c) 2 volume := by
    apply (memLp_indicator_iff_restrict (s:=Ioo c.val.left c.val.right) (f:=(q c).eval) (μ:=volume) measurableSet_Ioo.nullMeasurableSet).mpr
    apply (memLp_two_iff_integrable_sq (q c).differentiable.continuous.aestronglyMeasurable).mpr
    have h := ((q c).differentiable.continuous.pow 2).intervalIntegrable (μ:=volume) c.val.left c.val.right
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le c.val.left_lt_right.le] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hv : MemLp v 2 (volume.restrict (Ioo domain.left domain.right)) :=
    (memLp_finsetSum Finset.univ (fun c _ => hterm c)).mono_measure Measure.restrict_le_self
  refine ⟨hv.toLp v,?_⟩
  intro c
  obtain ⟨hl,hr⟩ := M.cell_inside c.val (List.mem_toFinset.mp c.property)
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hl hr)
  filter_upwards [hv.coeFn_toLp.filter_mono (ae_mono hμ),ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=c.val.left) (b:=c.val.right))] with t ht hc
  rw [ht]
  change (∑ a,z a t)=(q c).eval t
  rw [Finset.sum_eq_single c]
  · exact Set.indicator_of_mem hc _
  · intro a _ hn
    refine Set.indicator_of_notMem (fun ha => ?_) _
    exact M.cells_interior_disjoint a.val c.val (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp c.property)
      (fun h => hn (Subtype.ext h)) t ha hc
  · simp

end SpaceTimeOptimality.Optimality
