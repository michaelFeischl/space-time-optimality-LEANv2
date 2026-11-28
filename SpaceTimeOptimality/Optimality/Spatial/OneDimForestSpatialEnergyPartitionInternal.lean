module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Analytic.OneDimOpenDomainBounded
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Physical integration over all leaves of a finite interval forest. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain roots)

open Classical in
/-- Actual leaf interiors partition the open PDE domain up to null endpoints. -/
theorem OneDimForestMesh.sum_cell_integral_eq_domain_internal
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) (hf : IntegrableOn f domain.openDomain volume) :
    (∑ T : M.cells.toFinset, ∫ x in T.val.oneDimClosedCell, f x ∂volume) =
      ∫ x in (domain.openDomain : Set _), f x ∂volume := by
  classical
  let D := M.cells.toFinset
  let O (T : SpatialInterval) := (T.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  have hclosed : (⋃ T ∈ D, T.oneDimClosedCell) = domain.oneDimClosedCell := by
    ext x
    change (x ∈ ⋃ T ∈ D, T.oneDimClosedCell) ↔ x 0 ∈ Icc domain.left domain.right
    rw [M.cells_cover_iff (x 0)]
    simp only [Set.mem_iUnion, exists_prop, D,List.mem_toFinset]
    rfl
  have hu := ae_eq_set_biUnion (μ := volume) (s := (D : Set SpatialInterval)) D.countable_toSet
    (t := O) (t' := SpatialInterval.oneDimClosedCell) (fun T _ => oneDimFE_openCell_ae_eq_closedCell T)
  change (⋃ T ∈ D, O T) =ᵐ[volume] (⋃ T ∈ D, T.oneDimClosedCell) at hu
  rw [hclosed] at hu
  have hsub (T) (hT : T ∈ D) : O T ⊆ domain.openDomain := by
    obtain ⟨hl,hr⟩ := M.cell_inside T (List.mem_toFinset.mp hT)
    exact fun _ hx => ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩
  have hdis : Set.Pairwise (↑D) (fun a b => Disjoint (O a) (O b)) := by
    intro a ha b hb hab
    exact Set.disjoint_left.mpr (fun x hxa hxb =>
      M.cells_interior_disjoint a b (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab (x 0) hxa hxb)
  have ha := integral_biUnion_finset D (fun T _ => T.openDomain.isOpen.measurableSet) hdis
    (fun T hT => hf.mono_set (hsub T hT))
  calc
    _ = ∑ T : D, ∫ x in O T.val, f x ∂volume :=
      Finset.sum_congr rfl (fun T _ => setIntegral_congr_set (oneDimFE_openCell_ae_eq_closedCell T.val).symm)
    _ = ∑ T ∈ D, ∫ x in O T, f x ∂volume := by rw [← Finset.sum_attach D]; rfl
    _ = ∫ x in ⋃ T ∈ D, O T, f x ∂volume := ha.symm
    _ = _ := setIntegral_congr_set (hu.trans (oneDimFE_openCell_ae_eq_closedCell domain).symm)

open Classical in
/-- The physical scalar L² norm is the sum of the restricted cell energies. -/
theorem OneDimForestMesh.sum_cell_restriction_sq_internal (f : SpatialL2 ⟨1,by decide⟩ domain.openDomain) :
    (∑ T : M.cells.toFinset, ‖oneDimCellL2RestrictionInternal M ⟨T.val,List.mem_toFinset.mp T.property⟩ f‖^2) =
      ‖f‖^2 := by
  let F : Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := f
  have hint : IntegrableOn (fun x => (F x)^2) (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) volume := by
    simpa only [IntegrableOn,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using L2.integrable_inner (𝕜 := ℝ) F F
  have h := M.sum_cell_integral_eq_domain_internal _ hint
  refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) (h.trans ?_)
  · let t := (⟨T.val,List.mem_toFinset.mp T.property⟩ : {c // c ∈ M.cells})
    let R := oneDimCellL2RestrictionInternal M t f
    rw [← real_inner_self_eq_norm_sq R,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [oneDimCellL2RestrictionInternal_ae M t f] with x hx
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hx]
  · change _ = ‖F‖^2
    rw [← real_inner_self_eq_norm_sq F,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

open Classical in
/-- The ambient V norm is the sum of the actual weak-gradient coordinate
energies on the spatial leaves. -/
theorem OneDimForestMesh.sum_cell_weak_gradient_sq_internal
    (u : SpatialH10 ⟨1,by decide⟩ domain.openDomain) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let G : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      SpatialH10.gradient ⟨1,by decide⟩ domain.openDomain u
    (∑ T : M.cells.toFinset, ∫ x in T.val.oneDimClosedCell, ((G x) 0)^2 ∂volume) = ‖u‖^2 := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro G
  have he (x : EuclideanSpace ℝ (Fin 1)) : ⟪G x,G x⟫_ℝ = ((G x) 0)^2 := by
    rw [real_inner_self_eq_norm_sq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one]
  have hint : IntegrableOn (fun x => ((G x) 0)^2) (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) volume := by
    simpa only [IntegrableOn,he] using L2.integrable_inner (𝕜 := ℝ) G G
  refine (M.sum_cell_integral_eq_domain_internal _ hint).trans ?_
  rw [spatialH10_norm_eq_gradientNorm,SpatialH10.gradientNorm]
  change _ = ‖G‖^2
  rw [← real_inner_self_eq_norm_sq G,L2.inner_def]
  simp only [he]

end SpaceTimeOptimality.Optimality
