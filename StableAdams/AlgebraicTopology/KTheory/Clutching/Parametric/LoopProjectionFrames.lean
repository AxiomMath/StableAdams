module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjection
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.HemisphereFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.HomotopicTransitions
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Endpoints
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjection
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Actual hemisphere frames for a parametric unitary loop projection

The rotation column has a common lower pole value. Multiplying its frame by
the input unitary makes the upper pole value common as well. The two frames
therefore descend jointly in the parameter to the closed hemispheres.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {X : Type} [TopologicalSpace X]
variable {N : ℕ}

private def parametricRotationColumn
    (U : C(X × CircleOne, UnitaryMatrices N))
    (p : (X × CircleOne) × unitInterval) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  rotationColumn (rotationCos p.2) (rotationSin p.2) 1 (U p.1).1

private theorem continuous_parametricRotationColumn
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    Continuous (parametricRotationColumn U) := by
  change Continuous (fun z : (X × CircleOne) × unitInterval =>
    rotationColumn (rotationCos z.2) (rotationSin z.2) 1 (U z.1).1)
  simpa only [fullFamily_apply, UnitaryMatrices.toFullProjectionIso] using
    continuous_rotationColumn_of_projectionIso
      (UnitaryMatrices.toFullProjectionIso U)

private theorem parametricRotationCylinder_apply
    (U : C(X × CircleOne, UnitaryMatrices N))
    (p : (X × CircleOne) × unitInterval) :
    rotationFamily (UnitaryMatrices.toFullProjectionIso U) p =
      (parametricRotationColumn U p * (parametricRotationColumn U p)ᴴ).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  dsimp [rotationFamily, ProjectionFamily.reindex, rotationSumFamily,
    parametricRotationColumn, UnitaryMatrices.toFullProjectionIso]
  simp only [fullFamily_apply]
  rfl

private theorem parametricRotationColumn_gram
    (U : C(X × CircleOne, UnitaryMatrices N))
    (p : (X × CircleOne) × unitInterval) :
    (parametricRotationColumn U p)ᴴ * parametricRotationColumn U p = 1 := by
  exact rotationColumn_gram (rotationCos p.2) (rotationSin p.2)
    1 (U p.1).1 (IsStarProjection.one _)
    (U p.1).2.1 (star_rotationCos p.2) (star_rotationSin p.2)
    (rotationCos_mul_self_add_rotationSin_mul_self p.2)

/-- The rotation column gives a jointly continuous finite frame from the
cylinder projection to a full rank N family. -/
private def parametricRotationCylinderFrame
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    ProjectionIso (rotationFamily (UnitaryMatrices.toFullProjectionIso U))
      (fullFamily ((X × CircleOne) × unitInterval) N) where
  hom p := ((parametricRotationColumn U p)ᴴ).submatrix
    (Equiv.refl (Fin N)) finSumFinEquiv.symm
  continuous_hom := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_parametricRotationColumn U).matrix_conjTranspose.matrix_elem
      i (finSumFinEquiv.symm j)
  adjoint_mul p := by
    rw [parametricRotationCylinder_apply]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
    simpa only [Equiv.refl_apply, Matrix.submatrix_id_id] using
      Matrix.submatrix_mul_equiv (parametricRotationColumn U p)
        (parametricRotationColumn U p)ᴴ finSumFinEquiv.symm (Equiv.refl (Fin N))
        finSumFinEquiv.symm
  mul_adjoint p := by
    rw [fullFamily_apply]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
    simpa only [parametricRotationColumn_gram, Matrix.submatrix_one_equiv] using
      Matrix.submatrix_mul_equiv (parametricRotationColumn U p)ᴴ
        (parametricRotationColumn U p) (Equiv.refl (Fin N)) finSumFinEquiv.symm
        (Equiv.refl (Fin N))

private theorem parametricRotationColumn_zero
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (u : CircleOne) :
    parametricRotationColumn U ((x, u), 0) =
      Matrix.fromRows (1 : Matrix (Fin N) (Fin N) ℂ) 0 := by
  simp [parametricRotationColumn, rotationColumn]

private theorem parametricRotationColumn_one
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (u : CircleOne) :
    parametricRotationColumn U ((x, u), 1) =
      Matrix.fromRows (0 : Matrix (Fin N) (Fin N) ℂ) (U (x, u)).1 := by
  simp [parametricRotationColumn, rotationColumn]

private theorem parametricUpperFrame_endpoint
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (u : CircleOne) :
    (U (x, u)).1 * ((parametricRotationColumn U ((x, u), 1))ᴴ) =
      Matrix.fromCols (0 : Matrix (Fin N) (Fin N) ℂ) 1 := by
  rw [parametricRotationColumn_one]
  simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_fromCols, (U (x, u)).2.2]

private theorem parametricMul_submatrix_finSum
    (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin N ⊕ Fin N) ℂ) :
    A * B.submatrix (Equiv.refl (Fin N)) finSumFinEquiv.symm =
      (A * B).submatrix (Equiv.refl (Fin N)) finSumFinEquiv.symm := by
  have hA : A.submatrix (Equiv.refl (Fin N)) (Equiv.refl (Fin N)) = A := by
    ext i j
    rfl
  simpa only [hA] using
    Matrix.submatrix_mul_equiv A B (Equiv.refl (Fin N))
      (Equiv.refl (Fin N)) finSumFinEquiv.symm

private theorem parametricLowerFrame_zero
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (u v : CircleOne) :
    (parametricRotationCylinderFrame U).hom ((x, u), 0) =
      (parametricRotationCylinderFrame U).hom ((x, v), 0) := by
  change ((parametricRotationColumn U ((x, u), 0))ᴴ).submatrix
    (Equiv.refl (Fin N)) finSumFinEquiv.symm =
    ((parametricRotationColumn U ((x, v), 0))ᴴ).submatrix
      (Equiv.refl (Fin N)) finSumFinEquiv.symm
  rw [parametricRotationColumn_zero, parametricRotationColumn_zero]

private theorem parametricUpperFrame_one
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (u v : CircleOne) :
    (U (x, u)).1 * (parametricRotationCylinderFrame U).hom ((x, u), 1) =
      (U (x, v)).1 * (parametricRotationCylinderFrame U).hom ((x, v), 1) := by
  change (U (x, u)).1 * ((parametricRotationColumn U ((x, u), 1))ᴴ).submatrix
    (Equiv.refl (Fin N)) finSumFinEquiv.symm =
    (U (x, v)).1 * ((parametricRotationColumn U ((x, v), 1))ᴴ).submatrix
      (Equiv.refl (Fin N)) finSumFinEquiv.symm
  rw [parametricMul_submatrix_finSum, parametricMul_submatrix_finSum,
    parametricUpperFrame_endpoint, parametricUpperFrame_endpoint]


private theorem parametricCircleSuspension_rel_of_eq
    (t t' : unitInterval) (u u' : CircleOne)
    (h : Suspension.mk t u = Suspension.mk t' u') :
    Suspension.Rel CircleOne (t, u) (t', u') := by
  have hs : Suspension.sphereRepresentative (t, u) =
      Suspension.sphereRepresentative (t', u') := by
    have hh := congrArg (Suspension.sphereMap
      (E := EuclideanSpace ℝ (Fin 2))) h
    simpa only [Suspension.sphereMap_mk] using hh
  exact Suspension.sphereRepresentative_eq_imp_rel _ _ hs

private theorem parametricLowerHalfCylinder_factors
    {Y : Type*} (f : CircleOne × unitInterval → Y)
    (hzero : ∀ u v : CircleOne, f (u, 0) = f (v, 0)) :
    Function.FactorsThrough
      (fun y : LowerHalfCylinder => f (y.1.2, y.1.1))
      lowerHalfCylinderMap := by
  intro a b hab
  have hs : Suspension.mk a.1.1 a.1.2 = Suspension.mk b.1.1 b.1.2 := by
    apply (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).injective
    exact congrArg Subtype.val hab
  obtain ⟨ht, h0 | h1 | hu⟩ :=
    parametricCircleSuspension_rel_of_eq a.1.1 b.1.1 a.1.2 b.1.2 hs
  · change a.1.1 = b.1.1 at ht
    change a.1.1 = 0 at h0
    have hb0 : b.1.1 = 0 := ht.symm.trans h0
    change f (a.1.2, a.1.1) = f (b.1.2, b.1.1)
    rw [h0, hb0]
    exact hzero a.1.2 b.1.2
  · exfalso
    have ha := a.2
    change a.1.1 = 1 at h1
    have ha1 := congrArg Subtype.val h1
    change ((a.1.1 : unitInterval) : ℝ) = 1 at ha1
    linarith
  · change a.1.1 = b.1.1 at ht
    have hab' : a = b := by
      apply Subtype.ext
      exact Prod.ext ht hu
    exact congrArg (fun y : LowerHalfCylinder => f (y.1.2, y.1.1)) hab'

private theorem parametricUpperHalfCylinder_factors
    {Y : Type*} (f : CircleOne × unitInterval → Y)
    (hone : ∀ u v : CircleOne, f (u, 1) = f (v, 1)) :
    Function.FactorsThrough
      (fun y : UpperHalfCylinder => f (y.1.2, y.1.1))
      upperHalfCylinderMap := by
  intro a b hab
  have hs : Suspension.mk a.1.1 a.1.2 = Suspension.mk b.1.1 b.1.2 := by
    apply (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).injective
    exact congrArg Subtype.val hab
  obtain ⟨ht, h0 | h1 | hu⟩ :=
    parametricCircleSuspension_rel_of_eq a.1.1 b.1.1 a.1.2 b.1.2 hs
  · exfalso
    have ha := a.2
    change a.1.1 = 0 at h0
    have ha0 := congrArg Subtype.val h0
    change ((a.1.1 : unitInterval) : ℝ) = 0 at ha0
    linarith
  · change a.1.1 = b.1.1 at ht
    change a.1.1 = 1 at h1
    have hb1 : b.1.1 = 1 := ht.symm.trans h1
    change f (a.1.2, a.1.1) = f (b.1.2, b.1.1)
    rw [h1, hb1]
    exact hone a.1.2 b.1.2
  · change a.1.1 = b.1.1 at ht
    have hab' : a = b := by
      apply Subtype.ext
      exact Prod.ext ht hu
    exact congrArg (fun y : UpperHalfCylinder => f (y.1.2, y.1.1)) hab'

private def parametricLowerFrameRaw
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C(X × LowerHalfCylinder, Matrix (Fin N) (Fin (N + N)) ℂ) := by
  refine ⟨fun p => (parametricRotationCylinderFrame U).hom
    ((p.1, p.2.1.2), p.2.1.1), ?_⟩
  exact (parametricRotationCylinderFrame U).continuous_hom.comp (by fun_prop)

private def parametricUpperFrameRaw
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C(X × UpperHalfCylinder, Matrix (Fin N) (Fin (N + N)) ℂ) := by
  refine ⟨fun p => (U (p.1, p.2.1.2)).1 *
    (parametricRotationCylinderFrame U).hom ((p.1, p.2.1.2), p.2.1.1), ?_⟩
  have hU : Continuous (fun p : X × UpperHalfCylinder => (U (p.1, p.2.1.2)).1) :=
    continuous_subtype_val.comp (U.continuous.comp (by fun_prop))
  have hF : Continuous (fun p : X × UpperHalfCylinder =>
      (parametricRotationCylinderFrame U).hom ((p.1, p.2.1.2), p.2.1.1)) :=
    (parametricRotationCylinderFrame U).continuous_hom.comp (by fun_prop)
  exact hU.matrix_mul hF

private def parametricLowerFrameSlice
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) :
    C(LowerHalfCylinder, Matrix (Fin N) (Fin (N + N)) ℂ) :=
  ⟨fun y => parametricLowerFrameRaw U (x, y),
    (parametricLowerFrameRaw U).continuous.comp
      (continuous_const.prodMk continuous_id)⟩

private def parametricUpperFrameSlice
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) :
    C(UpperHalfCylinder, Matrix (Fin N) (Fin (N + N)) ℂ) :=
  ⟨fun y => parametricUpperFrameRaw U (x, y),
    (parametricUpperFrameRaw U).continuous.comp
      (continuous_const.prodMk continuous_id)⟩

private theorem parametricLowerFrameSlice_factors
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) :
    Function.FactorsThrough (parametricLowerFrameSlice U x)
      lowerHalfCylinderMap := by
  exact parametricLowerHalfCylinder_factors
    (fun p => (parametricRotationCylinderFrame U).hom ((x, p.1), p.2))
    (parametricLowerFrame_zero U x)

private theorem parametricUpperFrameSlice_factors
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) :
    Function.FactorsThrough (parametricUpperFrameSlice U x)
      upperHalfCylinderMap := by
  exact parametricUpperHalfCylinder_factors
    (fun p => (U (x, p.1)).1 *
      (parametricRotationCylinderFrame U).hom ((x, p.1), p.2))
    (parametricUpperFrame_one U x)

variable [LocallyCompactSpace X]

private def parametricLowerFrameHom
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C(X × Lower, Matrix (Fin N) (Fin (N + N)) ℂ) := by
  let out : X × Lower → Matrix (Fin N) (Fin (N + N)) ℂ := fun p =>
    lowerHalfCylinderMap_isQuotientMap.lift
      (parametricLowerFrameSlice U p.1)
      (parametricLowerFrameSlice_factors U p.1) p.2
  refine ⟨out, ?_⟩
  apply lowerHalfCylinderMap_isQuotientMap.continuous_lift_prod_right
  have heq : (fun p : X × LowerHalfCylinder =>
      out (p.1, lowerHalfCylinderMap p.2)) = parametricLowerFrameRaw U := by
    funext p
    exact DFunLike.congr_fun
      (lowerHalfCylinderMap_isQuotientMap.lift_comp
        (parametricLowerFrameSlice U p.1)
        (parametricLowerFrameSlice_factors U p.1)) p.2
  rw [heq]
  exact (parametricLowerFrameRaw U).continuous

private def parametricUpperFrameHom
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C(X × Upper, Matrix (Fin N) (Fin (N + N)) ℂ) := by
  let out : X × Upper → Matrix (Fin N) (Fin (N + N)) ℂ := fun p =>
    upperHalfCylinderMap_isQuotientMap.lift
      (parametricUpperFrameSlice U p.1)
      (parametricUpperFrameSlice_factors U p.1) p.2
  refine ⟨out, ?_⟩
  apply upperHalfCylinderMap_isQuotientMap.continuous_lift_prod_right
  have heq : (fun p : X × UpperHalfCylinder =>
      out (p.1, upperHalfCylinderMap p.2)) = parametricUpperFrameRaw U := by
    funext p
    exact DFunLike.congr_fun
      (upperHalfCylinderMap_isQuotientMap.lift_comp
        (parametricUpperFrameSlice U p.1)
        (parametricUpperFrameSlice_factors U p.1)) p.2
  rw [heq]
  exact (parametricUpperFrameRaw U).continuous

private theorem parametricLowerFrameHom_map
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (y : LowerHalfCylinder) :
    parametricLowerFrameHom U (x, lowerHalfCylinderMap y) =
      (parametricRotationCylinderFrame U).hom ((x, y.1.2), y.1.1) := by
  exact DFunLike.congr_fun
    (lowerHalfCylinderMap_isQuotientMap.lift_comp
      (parametricLowerFrameSlice U x)
      (parametricLowerFrameSlice_factors U x)) y

private theorem parametricUpperFrameHom_map
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (y : UpperHalfCylinder) :
    parametricUpperFrameHom U (x, upperHalfCylinderMap y) =
      (U (x, y.1.2)).1 *
        (parametricRotationCylinderFrame U).hom ((x, y.1.2), y.1.1) := by
  exact DFunLike.congr_fun
    (upperHalfCylinderMap_isQuotientMap.lift_comp
      (parametricUpperFrameSlice U x)
      (parametricUpperFrameSlice_factors U x)) y


private theorem parametricLoopSphereProjection_lower_map
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X)
    (y : LowerHalfCylinder) :
    (parametricLoopSphereProjection U).pullback
      (parametricLowerInclusion X) (x, lowerHalfCylinderMap y) =
      rotationFamily (UnitaryMatrices.toFullProjectionIso U)
        ((x, y.1.2), y.1.1) := by
  change parametricLoopSuspensionProjection U
    (x, (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm
        ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
          (by norm_num)) (Suspension.mk y.1.1 y.1.2))) = _
  rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).symm_apply_apply]
  rfl

private theorem parametricLoopSphereProjection_upper_map
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X)
    (y : UpperHalfCylinder) :
    (parametricLoopSphereProjection U).pullback
      (parametricUpperInclusion X) (x, upperHalfCylinderMap y) =
      rotationFamily (UnitaryMatrices.toFullProjectionIso U)
        ((x, y.1.2), y.1.1) := by
  change parametricLoopSuspensionProjection U
    (x, (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm
        ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
          (by norm_num)) (Suspension.mk y.1.1 y.1.2))) = _
  rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).symm_apply_apply]
  rfl

private def parametricLoopUnitaryCylinder
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C((X × CircleOne) × unitInterval, UnitaryMatrices N) :=
  U.comp ⟨Prod.fst, continuous_fst⟩

private def parametricUpperCylinderFrame
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    ProjectionIso (rotationFamily (UnitaryMatrices.toFullProjectionIso U))
      (fullFamily ((X × CircleOne) × unitInterval) N) :=
  (parametricRotationCylinderFrame U).trans
    (UnitaryMatrices.toFullProjectionIso (parametricLoopUnitaryCylinder U))

/-- The lower hemisphere has an actual finite matrix frame, jointly
continuous in the external parameter. -/
def parametricLoopSphereLowerIso
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    ProjectionIso
      ((parametricLoopSphereProjection U).pullback
        (parametricLowerInclusion X))
      (fullFamily (X × Lower) N) where
  hom p := parametricLowerFrameHom U p
  continuous_hom := (parametricLowerFrameHom U).continuous
  adjoint_mul p := by
    rcases p with ⟨x, y⟩
    obtain ⟨c, rfl⟩ := lowerHalfCylinderMap_surjective y
    rw [parametricLowerFrameHom_map, parametricLoopSphereProjection_lower_map]
    exact (parametricRotationCylinderFrame U).adjoint_mul ((x, c.1.2), c.1.1)
  mul_adjoint p := by
    rcases p with ⟨x, y⟩
    obtain ⟨c, rfl⟩ := lowerHalfCylinderMap_surjective y
    rw [parametricLowerFrameHom_map, fullFamily_apply]
    simpa only [fullFamily_apply] using
      (parametricRotationCylinderFrame U).mul_adjoint ((x, c.1.2), c.1.1)

/-- The upper hemisphere frame uses the input unitary to make the upper
pole independent of the circle coordinate. -/
def parametricLoopSphereUpperIso
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    ProjectionIso
      ((parametricLoopSphereProjection U).pullback
        (parametricUpperInclusion X))
      (fullFamily (X × Upper) N) where
  hom p := parametricUpperFrameHom U p
  continuous_hom := (parametricUpperFrameHom U).continuous
  adjoint_mul p := by
    rcases p with ⟨x, y⟩
    obtain ⟨c, rfl⟩ := upperHalfCylinderMap_surjective y
    rw [parametricUpperFrameHom_map, parametricLoopSphereProjection_upper_map]
    exact (parametricUpperCylinderFrame U).adjoint_mul ((x, c.1.2), c.1.1)
  mul_adjoint p := by
    rcases p with ⟨x, y⟩
    obtain ⟨c, rfl⟩ := upperHalfCylinderMap_surjective y
    rw [parametricUpperFrameHom_map, fullFamily_apply]
    have h := (parametricUpperCylinderFrame U).mul_adjoint
      ((x, c.1.2), c.1.1)
    change ((U (x, c.1.2)).1 *
      (parametricRotationCylinderFrame U).hom ((x, c.1.2), c.1.1)) *
      ((U (x, c.1.2)).1 *
        (parametricRotationCylinderFrame U).hom ((x, c.1.2), c.1.1))ᴴ =
      fullFamily ((X × CircleOne) × unitInterval) N
        ((x, c.1.2), c.1.1) at h
    simpa only [fullFamily_apply] using h

private def parametricLowerEquatorRep (u : CircleOne) : LowerHalfCylinder :=
  ⟨(StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, u), le_refl _⟩

private def parametricUpperEquatorRep (u : CircleOne) : UpperHalfCylinder :=
  ⟨(StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, u), le_refl _⟩

private theorem parametricLowerEquatorRep_map (u : CircleOne) :
    lowerHalfCylinderMap (parametricLowerEquatorRep u) = circleToLower u := rfl

private theorem parametricUpperEquatorRep_map (u : CircleOne) :
    upperHalfCylinderMap (parametricUpperEquatorRep u) = circleToUpper u := rfl

/-- The actual change of the two parametric hemisphere frames is the
adjoint of the input unitary matrix at every parameter and equator point. -/
theorem parametricLoopSphereTransition
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (u : CircleOne) :
    (parametricLoopSphereLowerIso U).hom (x, circleToLower u) *
      ((parametricLoopSphereUpperIso U).hom (x, circleToUpper u))ᴴ =
        ((U (x, u)).1)ᴴ := by
  rw [← parametricLowerEquatorRep_map u,
    ← parametricUpperEquatorRep_map u]
  change parametricLowerFrameHom U
      (x, lowerHalfCylinderMap (parametricLowerEquatorRep u)) *
    (parametricUpperFrameHom U
      (x, upperHalfCylinderMap (parametricUpperEquatorRep u)))ᴴ = _
  rw [parametricLowerFrameHom_map, parametricUpperFrameHom_map]
  let F := (parametricRotationCylinderFrame U).hom
    ((x, u), StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime)
  have hF : F * Fᴴ = 1 := by
    simpa only [F, fullFamily_apply] using
      (parametricRotationCylinderFrame U).mul_adjoint
        ((x, u), StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime)
  change F * ((U (x, u)).1 * F)ᴴ = ((U (x, u)).1)ᴴ
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hF, Matrix.one_mul]


/-- Pointwise adjoint of a continuous family of genuine finite unitary
circle loops. -/
def parametricUnitaryAdjointLoop
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C(X × CircleOne, UnitaryMatrices N) := by
  refine ⟨fun p => ⟨(U p).1ᴴ, ?_⟩, ?_⟩
  · constructor
    · simpa only [Matrix.conjTranspose_conjTranspose] using (U p).2.2
    · simpa only [Matrix.conjTranspose_conjTranspose] using (U p).2.1
  · apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp U.continuous).matrix_conjTranspose

/-- Every jointly continuous finite unitary family is exactly the actual
hemisphere transition of a jointly continuous finite projection family on
`X × SphereTwo`. -/
theorem parametricLoopSphereTransition_realizes
    (U : C(X × CircleOne, UnitaryMatrices N)) (x : X) (u : CircleOne) :
    (parametricLoopSphereLowerIso (parametricUnitaryAdjointLoop U)).hom
        (x, circleToLower u) *
      ((parametricLoopSphereUpperIso (parametricUnitaryAdjointLoop U)).hom
        (x, circleToUpper u))ᴴ = (U (x, u)).1 := by
  rw [parametricLoopSphereTransition]
  exact Matrix.conjTranspose_conjTranspose _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
