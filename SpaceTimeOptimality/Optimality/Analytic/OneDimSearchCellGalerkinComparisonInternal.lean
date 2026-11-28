module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalSearchWeightInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellGradientInternal

/-! Spatial polynomial competitors for the two physical search
projections on a leaf of an arbitrary comparison mesh. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
  (p : {q : ℕ // 1≤q}) (M : OneDimForestMesh domain roots)
  (T : {c : SpatialInterval // c∈M.cells})

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "Z" => Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)

/-- The search gradient polynomial formed from an actual FE function is
exactly its weak gradient, restricted to the physical comparison leaf. -/
theorem oneDimSearchCell_gradientPolynomial_internal (w : SpatialH10 n₁ Ω)
    (hw : w∈oneDimConformingFESpace domain roots p M) :
    T.val.searchCellPolynomialMapInternal p.val true (oneDimFECellPolynomial domain roots p M w hw T) =
      oneDimFECellGradientCoordinateInternal domain roots M w T := by
  rw [oneDimFECellGradientCoordinate_eq_polynomialDerivativeLp_internal domain roots p M w hw T]
  apply Lp.ext
  have h := T.val.searchCellPolynomialMapInternal_gradient_ae p.val (oneDimFECellPolynomial domain roots p M w hw T)
  simp only [Polynomial.deriv] at h
  exact h.trans (oneDimFECellPolynomialDerivativeLpInternal_ae domain roots p M w hw T).symm

/-- On this same leaf the spatial search value polynomial reproduces the
FE value and, for its lower-degree witness, its physical Laplacian. -/
theorem oneDimSearchCell_valueLaplacianPolynomials_internal (w : SpatialH10 n₁ Ω)
    (hw : w∈oneDimConformingFESpace domain roots p M) :
    (T.val.searchCellPolynomialMapInternal p.val false (oneDimFECellPolynomial domain roots p M w hw T) =
      oneDimCellL2RestrictionInternal M T w.value.val) ∧
    ∃ q : degreeLT ℝ (p.val+1), T.val.searchCellPolynomialMapInternal p.val false q =
      oneDimFECellLaplacianLpInternal domain roots p M w hw T := by
  constructor
  · apply Lp.ext
    exact (T.val.searchCellPolynomialMapInternal_value_ae p.val _).trans
      ((oneDimFECellPolynomial_value_ae domain roots p M w hw T).symm.trans
        (oneDimCellL2RestrictionInternal_ae M T w.value.val).symm)
  · let l := oneDimFECellLaplacianPolynomialInternal domain roots p M w hw T
    have hd : l.natDegree≤p.val-2 := oneDimFECellLaplacianPolynomialInternal_natDegree domain roots p M w hw T
    have hlt : l.natDegree<p.val+1 := by omega
    have hq : l∈degreeLT ℝ (p.val+1) := mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hlt))
    refine ⟨⟨l,hq⟩,Lp.ext ?_⟩
    exact (T.val.searchCellPolynomialMapInternal_value_ae p.val ⟨l,hq⟩).trans
      (oneDimFECellLaplacianLpInternal_ae domain roots p M w hw T).symm

/-- Pointwise-in-time best approximation on the comparison leaf.
The search gradient can be tested against the genuine gradient of w.
For any FE velocity b, the value search can be tested against b−Δw. -/
theorem oneDimSearchCell_galerkinCompetitors_internal
    (w b : SpatialH10 n₁ Ω) (hw : w∈oneDimConformingFESpace domain roots p M)
    (hb : b∈oneDimConformingFESpace domain roots p M) (g f : Z) :
    ‖g-T.val.searchCellProjectorInternal p.val true g‖ ≤ ‖g-oneDimFECellGradientCoordinateInternal domain roots M w T‖ ∧
    ‖f-T.val.searchCellProjectorInternal p.val false f‖ ≤
      ‖f-oneDimCellL2RestrictionInternal M T b.value.val+oneDimFECellLaplacianLpInternal domain roots p M w hw T‖ := by
  constructor
  · exact (T.val.searchCellProjector_error_le_internal p.val true g _).trans_eq
      (congrArg (fun y : Z => ‖g-y‖) (oneDimSearchCell_gradientPolynomial_internal p M T w hw))
  · let q := oneDimFECellPolynomial domain roots p M b hb T
    obtain ⟨l,hl⟩ := (oneDimSearchCell_valueLaplacianPolynomials_internal p M T w hw).2
    have hbq := (oneDimSearchCell_valueLaplacianPolynomials_internal p M T b hb).1
    apply (T.val.searchCellProjector_error_le_internal p.val false f (q-l)).trans_eq
    rw [map_sub,show T.val.searchCellPolynomialMapInternal p.val false q=_ from hbq,hl]
    exact congrArg norm (by abel)

end SpaceTimeOptimality.Optimality
