module
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceFixedInternal
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Degrees
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceAffineSimplexInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceAffineVolumeInternal
@[expose] public section
open MvPolynomial MeasureTheory
namespace SpaceTimeOptimality.Optimality

theorem planeNVBPolynomial_affineBind_totalDegree_le_internal
    (g : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1)
    (q : MvPolynomial (Fin 2) ℝ) :
    (bind₁ g q).totalDegree ≤ q.totalDegree := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  calc
    (C (q.coeff d)*∏ i ∈ d.support,g i ^ d i).totalDegree ≤
        (C (q.coeff d)).totalDegree+
          (∏ i ∈ d.support,g i ^ d i).totalDegree := totalDegree_mul ..
    _ ≤ ∑ i ∈ d.support,(g i ^ d i).totalDegree := by
      simpa using totalDegree_finsetProd d.support (fun i => g i ^ d i)
    _ ≤ ∑ i ∈ d.support,d i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (totalDegree_pow (g i) (d i)).trans
        (Nat.mul_le_mul_left _ (hg i)) |>.trans_eq (by simp)
    _ ≤ q.totalDegree := by
      simpa only [Finsupp.sum] using (le_totalDegree hd)

/-- Polynomial coordinate functions of a physical planar affine map. -/
noncomputable def planeNVBPolynomial_affineCoordinateInternal
    (F : NVBPlane ≃ᵃ[ℝ] NVBPlane) (i : Fin 2) :
    MvPolynomial (Fin 2) ℝ :=
  C ((F 0) i) +
    C ((F.linear (EuclideanSpace.single 0 1)) i) * X 0 +
    C ((F.linear (EuclideanSpace.single 1 1)) i) * X 1

theorem planeNVBPolynomial_affineCoordinate_degree_internal
    (F : NVBPlane ≃ᵃ[ℝ] NVBPlane) (i : Fin 2) :
    (planeNVBPolynomial_affineCoordinateInternal F i).totalDegree ≤ 1 := by
  unfold planeNVBPolynomial_affineCoordinateInternal
  have h0 : (C ((F 0) i) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    simp [totalDegree_C]
  have h1 (j : Fin 2) :
      (C ((F.linear (EuclideanSpace.single j 1)) i) * X j :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    exact (totalDegree_mul ..).trans (by simp [totalDegree_C,totalDegree_X])
  exact (totalDegree_add ..).trans
    (max_le ( (totalDegree_add ..).trans (max_le h0 (h1 0))) (h1 1))

theorem planeNVBPolynomial_affineCoordinate_eval_internal
    (F : NVBPlane ≃ᵃ[ℝ] NVBPlane) (i : Fin 2) (x : NVBPlane) :
    MvPolynomial.eval (fun j => x j)
      (planeNVBPolynomial_affineCoordinateInternal F i) = (F x) i := by
  have hx : x = x 0 • EuclideanSpace.single 0 (1:ℝ) +
      x 1 • EuclideanSpace.single 1 (1:ℝ) := by
    ext j
    fin_cases j <;> simp
  have hF : F x = F 0 + F.linear x := by
    have hh : F x = F.linear x + F 0 := by
      simpa using F.map_vadd (0:NVBPlane) x
    simpa only [add_comm] using hh
  rw [hF,hx]
  simp [planeNVBPolynomial_affineCoordinateInternal, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, mul_comm,
    add_comm, add_assoc]

/-- Pullback of a multivariate polynomial along an actual planar affine
equivalence, retaining its degree. -/
noncomputable def planeNVBPolynomial_affinePullbackInternal
    (F : NVBPlane ≃ᵃ[ℝ] NVBPlane)
    (q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  bind₁ (planeNVBPolynomial_affineCoordinateInternal F) q

theorem planeNVBPolynomial_affinePullback_degree_internal
    (F : NVBPlane ≃ᵃ[ℝ] NVBPlane)
    (q : MvPolynomial (Fin 2) ℝ) :
    (planeNVBPolynomial_affinePullbackInternal F q).totalDegree ≤ q.totalDegree := by
  exact planeNVBPolynomial_affineBind_totalDegree_le_internal _
    (planeNVBPolynomial_affineCoordinate_degree_internal F) q

theorem planeNVBPolynomial_affinePullback_eval_internal
    (F : NVBPlane ≃ᵃ[ℝ] NVBPlane)
    (q : MvPolynomial (Fin 2) ℝ) (x : NVBPlane) :
    MvPolynomial.eval (fun i => x i)
      (planeNVBPolynomial_affinePullbackInternal F q) =
    MvPolynomial.eval (fun i => (F x) i) q := by
  unfold planeNVBPolynomial_affinePullbackInternal
  change aeval (fun i => x i) (bind₁ (planeNVBPolynomial_affineCoordinateInternal F) q) =
    aeval (fun i => (F x) i) q
  rw [aeval_bind₁]
  have hfun :
      (fun i => aeval (fun j => x j)
        (planeNVBPolynomial_affineCoordinateInternal F i)) =
      (fun i => (F x) i) := by
    funext i
    exact planeNVBPolynomial_affineCoordinate_eval_internal F i x
  rw [hfun]

/-- Exact facet L² covariance, written without dividing by either
physical edge length. -/
theorem TwoDimNVBTriangle.vertexAffine_facetTrace_internal
    (s t : TwoDimNVBTriangle) (i : Fin 3)
    (q : MvPolynomial (Fin 2) ℝ) :
    let F := s.vertexAffineEquivInternal t
    let Q := planeNVBPolynomial_affinePullbackInternal F q
    let es := s.triangle.faceOpposite i
    let et := t.triangle.faceOpposite i
    dist (es.points 0) (es.points 1) *
        ‖planeNVBFacetPolynomialTraceInternal t i q‖^2 =
      dist (et.points 0) (et.points 1) *
        ‖planeNVBFacetPolynomialTraceInternal s i Q‖^2 := by
  intro F Q es et
  have ht := planeNVBFacetPolynomialTrace_normSq_internal t i q
  have hs := planeNVBFacetPolynomialTrace_normSq_internal s i Q
  dsimp only at ht hs
  have heq : (∫ u in Set.Icc (0:ℝ) 1,
        (MvPolynomial.eval (fun j => (AffineMap.lineMap (et.points 0) (et.points 1) u) j) q)^2) =
      ∫ u in Set.Icc (0:ℝ) 1,
        (MvPolynomial.eval (fun j => (AffineMap.lineMap (es.points 0) (es.points 1) u) j) Q)^2 := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with u
    rw [planeNVBPolynomial_affinePullback_eval_internal F q,
      s.vertexAffineEquiv_faceLine_internal t i u]
  rw [ht,hs,heq]
  ring

theorem TwoDimNVBTriangle.vertexAffine_area_internal
    (s t : TwoDimNVBTriangle) :
    let F := s.vertexAffineEquivInternal t
    volume.real t.triangle.closedInterior =
      |F.linear.toContinuousLinearEquiv.toContinuousLinearMap.det| *
        volume.real s.triangle.closedInterior := by
  intro F
  have h := s.vertexAffine_cellIntegral_internal t (fun _ => (1:ℝ))
  simpa [MeasureTheory.integral_const, Measure.real_def] using h

theorem TwoDimNVBTriangle.vertexAffine_polynomialVolume_internal
    (s t : TwoDimNVBTriangle) (q : MvPolynomial (Fin 2) ℝ) :
    let F := s.vertexAffineEquivInternal t
    let Q := planeNVBPolynomial_affinePullbackInternal F q
    (∫ x in t.triangle.closedInterior,
        (MvPolynomial.eval (fun i => x i) q)^2) =
      |F.linear.toContinuousLinearEquiv.toContinuousLinearMap.det| *
        ∫ x in s.triangle.closedInterior,
          (MvPolynomial.eval (fun i => x i) Q)^2 := by
  intro F Q
  have h := s.vertexAffine_cellIntegral_internal t
    (fun x => (MvPolynomial.eval (fun i => x i) q)^2)
  change (∫ x in t.triangle.closedInterior,
      (MvPolynomial.eval (fun i => x i) q)^2) =
    |F.linear.toContinuousLinearEquiv.toContinuousLinearMap.det| *
      ∫ x in s.triangle.closedInterior,
        (MvPolynomial.eval (fun i => (F x) i) q)^2 at h
  simp_rw [←planeNVBPolynomial_affinePullback_eval_internal F q] at h
  exact h

end SpaceTimeOptimality.Optimality
