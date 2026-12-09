module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjection
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Endpoints
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSumReindex
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Every finite unitary loop is an actual S² projection transition

The rotation projector descended through the suspension has explicit unitary
frames on the two literal closed hemispheres. Their equator change of frame
is the pointwise adjoint of the input loop. Applying the construction to the
adjoint loop therefore realizes the input exactly, with no stabilizer.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {N : ℕ}

private def loopRotationColumnSum (U : C(CircleOne, UnitaryMatrices N))
    (x : CircleOne × unitInterval) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  rotationColumn (rotationCos x.2) (rotationSin x.2) 1 (U x.1).1

private theorem continuous_loopRotationColumnSum
    (U : C(CircleOne, UnitaryMatrices N)) :
    Continuous (loopRotationColumnSum U) := by
  change Continuous (fun z : CircleOne × unitInterval =>
    rotationColumn (rotationCos z.2) (rotationSin z.2) 1 (U z.1).1)
  simpa only [fullFamily_apply, UnitaryMatrices.toFullProjectionIso] using
    continuous_rotationColumn_of_projectionIso
      (UnitaryMatrices.toFullProjectionIso U)

private theorem loopRotationCylinder_apply
    (U : C(CircleOne, UnitaryMatrices N))
    (x : CircleOne × unitInterval) :
    loopRotationCylinder U x =
      (loopRotationColumnSum U x * (loopRotationColumnSum U x)ᴴ).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  dsimp [loopRotationCylinder, rotationFamily, ProjectionFamily.reindex,
    rotationSumFamily, loopRotationColumnSum, UnitaryMatrices.toFullProjectionIso]
  simp only [fullFamily_apply]
  rfl

private theorem loopRotationColumnSum_gram
    (U : C(CircleOne, UnitaryMatrices N))
    (x : CircleOne × unitInterval) :
    (loopRotationColumnSum U x)ᴴ * loopRotationColumnSum U x = 1 := by
  exact rotationColumn_gram (rotationCos x.2) (rotationSin x.2)
    1 (U x.1).1 (IsStarProjection.one _)
    (U x.1).2.1 (star_rotationCos x.2) (star_rotationSin x.2)
    (rotationCos_mul_self_add_rotationSin_mul_self x.2)

/-- The rotation column is a cylinder frame from the projection to the
full rank N family. It descends separately on the two half cylinders. -/
private def loopRotationCylinderFrame
    (U : C(CircleOne, UnitaryMatrices N)) :
    ProjectionIso (loopRotationCylinder U)
      (fullFamily (CircleOne × unitInterval) N) where
  hom x := ((loopRotationColumnSum U x)ᴴ).submatrix (Equiv.refl (Fin N)) finSumFinEquiv.symm
  continuous_hom := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_loopRotationColumnSum U).matrix_conjTranspose.matrix_elem
      i (finSumFinEquiv.symm j)
  adjoint_mul x := by
    rw [loopRotationCylinder_apply]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
    simpa only [Equiv.refl_apply, Matrix.submatrix_id_id] using
      Matrix.submatrix_mul_equiv (loopRotationColumnSum U x)
        (loopRotationColumnSum U x)ᴴ finSumFinEquiv.symm (Equiv.refl (Fin N))
        finSumFinEquiv.symm
  mul_adjoint x := by
    rw [fullFamily_apply]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
    simpa only [loopRotationColumnSum_gram, Matrix.submatrix_one_equiv] using
      Matrix.submatrix_mul_equiv (loopRotationColumnSum U x)ᴴ
        (loopRotationColumnSum U x) (Equiv.refl (Fin N)) finSumFinEquiv.symm
        (Equiv.refl (Fin N))

private theorem loopRotationColumnSum_zero
    (U : C(CircleOne, UnitaryMatrices N)) (u : CircleOne) :
    loopRotationColumnSum U (u, 0) =
      Matrix.fromRows (1 : Matrix (Fin N) (Fin N) ℂ) 0 := by
  simp [loopRotationColumnSum, rotationColumn]

private theorem loopRotationColumnSum_one
    (U : C(CircleOne, UnitaryMatrices N)) (u : CircleOne) :
    loopRotationColumnSum U (u, 1) =
      Matrix.fromRows (0 : Matrix (Fin N) (Fin N) ℂ) (U u).1 := by
  simp [loopRotationColumnSum, rotationColumn]

private theorem upperRotationFrame_endpoint
    (U : C(CircleOne, UnitaryMatrices N)) (u : CircleOne) :
    (U u).1 * ((loopRotationColumnSum U (u, 1))ᴴ) =
      Matrix.fromCols (0 : Matrix (Fin N) (Fin N) ℂ) 1 := by
  rw [loopRotationColumnSum_one]
  simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_fromCols, (U u).2.2]

private theorem mul_submatrix_finSum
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

private theorem lowerRotationFrame_zero
    (U : C(CircleOne, UnitaryMatrices N)) (u v : CircleOne) :
    (loopRotationCylinderFrame U).hom (u, 0) =
      (loopRotationCylinderFrame U).hom (v, 0) := by
  change ((loopRotationColumnSum U (u, 0))ᴴ).submatrix
    (Equiv.refl (Fin N)) finSumFinEquiv.symm =
    ((loopRotationColumnSum U (v, 0))ᴴ).submatrix
      (Equiv.refl (Fin N)) finSumFinEquiv.symm
  rw [loopRotationColumnSum_zero, loopRotationColumnSum_zero]

private theorem upperRotationFrame_one
    (U : C(CircleOne, UnitaryMatrices N)) (u v : CircleOne) :
    (U u).1 * (loopRotationCylinderFrame U).hom (u, 1) =
      (U v).1 * (loopRotationCylinderFrame U).hom (v, 1) := by
  change (U u).1 * ((loopRotationColumnSum U (u, 1))ᴴ).submatrix
    (Equiv.refl (Fin N)) finSumFinEquiv.symm =
    (U v).1 * ((loopRotationColumnSum U (v, 1))ᴴ).submatrix
      (Equiv.refl (Fin N)) finSumFinEquiv.symm
  rw [mul_submatrix_finSum, mul_submatrix_finSum,
    upperRotationFrame_endpoint, upperRotationFrame_endpoint]

private theorem circleSuspension_rel_of_eq
    (t t' : unitInterval) (u u' : CircleOne)
    (h : Suspension.mk t u = Suspension.mk t' u') :
    Suspension.Rel CircleOne (t, u) (t', u') := by
  have hs : Suspension.sphereRepresentative (t, u) =
      Suspension.sphereRepresentative (t', u') := by
    have hh := congrArg (Suspension.sphereMap
      (E := EuclideanSpace ℝ (Fin 2))) h
    simpa only [Suspension.sphereMap_mk] using hh
  exact Suspension.sphereRepresentative_eq_imp_rel _ _ hs

private theorem lowerHalfCylinderMap_factors
    {Y : Type*} (f : CircleOne × unitInterval → Y)
    (hzero : ∀ u v : CircleOne, f (u, 0) = f (v, 0)) :
    Function.FactorsThrough
      (fun x : LowerHalfCylinder => f (x.1.2, x.1.1))
      lowerHalfCylinderMap := by
  intro a b hab
  have hs : Suspension.mk a.1.1 a.1.2 = Suspension.mk b.1.1 b.1.2 := by
    apply (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).injective
    exact congrArg Subtype.val hab
  obtain ⟨ht, h0 | h1 | hu⟩ :=
    circleSuspension_rel_of_eq a.1.1 b.1.1 a.1.2 b.1.2 hs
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
    exact congrArg (fun x : LowerHalfCylinder => f (x.1.2, x.1.1)) hab'

private theorem upperHalfCylinderMap_factors
    {Y : Type*} (f : CircleOne × unitInterval → Y)
    (hone : ∀ u v : CircleOne, f (u, 1) = f (v, 1)) :
    Function.FactorsThrough
      (fun x : UpperHalfCylinder => f (x.1.2, x.1.1))
      upperHalfCylinderMap := by
  intro a b hab
  have hs : Suspension.mk a.1.1 a.1.2 = Suspension.mk b.1.1 b.1.2 := by
    apply (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).injective
    exact congrArg Subtype.val hab
  obtain ⟨ht, h0 | h1 | hu⟩ :=
    circleSuspension_rel_of_eq a.1.1 b.1.1 a.1.2 b.1.2 hs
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
    exact congrArg (fun x : UpperHalfCylinder => f (x.1.2, x.1.1)) hab'

private def lowerRotationFrameRaw
    (U : C(CircleOne, UnitaryMatrices N)) :
    C(LowerHalfCylinder, Matrix (Fin N) (Fin (N + N)) ℂ) := by
  refine ⟨fun x => (loopRotationCylinderFrame U).hom (x.1.2, x.1.1), ?_⟩
  exact (loopRotationCylinderFrame U).continuous_hom.comp
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val))

private def upperRotationFrameRaw
    (U : C(CircleOne, UnitaryMatrices N)) :
    C(UpperHalfCylinder, Matrix (Fin N) (Fin (N + N)) ℂ) := by
  refine ⟨fun x => (U x.1.2).1 *
    (loopRotationCylinderFrame U).hom (x.1.2, x.1.1), ?_⟩
  have hU : Continuous (fun x : UpperHalfCylinder => (U x.1.2).1) :=
    continuous_subtype_val.comp
      (U.continuous.comp (continuous_snd.comp continuous_subtype_val))
  have hF : Continuous (fun x : UpperHalfCylinder =>
      (loopRotationCylinderFrame U).hom (x.1.2, x.1.1)) :=
    (loopRotationCylinderFrame U).continuous_hom.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        (continuous_fst.comp continuous_subtype_val))
  exact hU.matrix_mul hF

private theorem lowerRotationFrameRaw_factors
    (U : C(CircleOne, UnitaryMatrices N)) :
    Function.FactorsThrough (lowerRotationFrameRaw U) lowerHalfCylinderMap := by
  exact lowerHalfCylinderMap_factors
    (fun x => (loopRotationCylinderFrame U).hom x)
    (lowerRotationFrame_zero U)

private theorem upperRotationFrameRaw_factors
    (U : C(CircleOne, UnitaryMatrices N)) :
    Function.FactorsThrough (upperRotationFrameRaw U) upperHalfCylinderMap := by
  exact upperHalfCylinderMap_factors
    (fun x => (U x.1).1 * (loopRotationCylinderFrame U).hom x)
    (upperRotationFrame_one U)

private def lowerRotationFrameHom
    (U : C(CircleOne, UnitaryMatrices N)) :
    C(Lower, Matrix (Fin N) (Fin (N + N)) ℂ) :=
  lowerHalfCylinderMap_isQuotientMap.lift
    (lowerRotationFrameRaw U) (lowerRotationFrameRaw_factors U)

private def upperRotationFrameHom
    (U : C(CircleOne, UnitaryMatrices N)) :
    C(Upper, Matrix (Fin N) (Fin (N + N)) ℂ) :=
  upperHalfCylinderMap_isQuotientMap.lift
    (upperRotationFrameRaw U) (upperRotationFrameRaw_factors U)

private theorem lowerRotationFrameHom_map
    (U : C(CircleOne, UnitaryMatrices N)) (x : LowerHalfCylinder) :
    lowerRotationFrameHom U (lowerHalfCylinderMap x) =
      (loopRotationCylinderFrame U).hom (x.1.2, x.1.1) := by
  exact DFunLike.congr_fun
    (lowerHalfCylinderMap_isQuotientMap.lift_comp
      (lowerRotationFrameRaw U) (lowerRotationFrameRaw_factors U)) x

private theorem upperRotationFrameHom_map
    (U : C(CircleOne, UnitaryMatrices N)) (x : UpperHalfCylinder) :
    upperRotationFrameHom U (upperHalfCylinderMap x) =
      (U x.1.2).1 * (loopRotationCylinderFrame U).hom (x.1.2, x.1.1) := by
  exact DFunLike.congr_fun
    (upperHalfCylinderMap_isQuotientMap.lift_comp
      (upperRotationFrameRaw U) (upperRotationFrameRaw_factors U)) x

private theorem loopSphereProjection_lower_map
    (U : C(CircleOne, UnitaryMatrices N)) (x : LowerHalfCylinder) :
    lowerRestriction (loopSphereProjection U) (lowerHalfCylinderMap x) =
      loopRotationCylinder U (x.1.2, x.1.1) := by
  change loopSuspensionProjection U
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)) (Suspension.mk x.1.1 x.1.2))) = _
  rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).symm_apply_apply]
  rfl

private theorem loopSphereProjection_upper_map
    (U : C(CircleOne, UnitaryMatrices N)) (x : UpperHalfCylinder) :
    upperRestriction (loopSphereProjection U) (upperHalfCylinderMap x) =
      loopRotationCylinder U (x.1.2, x.1.1) := by
  change loopSuspensionProjection U
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)) (Suspension.mk x.1.1 x.1.2))) = _
  rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).symm_apply_apply]
  rfl

private def loopUnitaryCylinder
    (U : C(CircleOne, UnitaryMatrices N)) :
    C(CircleOne × unitInterval, UnitaryMatrices N) :=
  U.comp ⟨Prod.fst, continuous_fst⟩

private def upperRotationCylinderFrame
    (U : C(CircleOne, UnitaryMatrices N)) :
    ProjectionIso (loopRotationCylinder U)
      (fullFamily (CircleOne × unitInterval) N) :=
  (loopRotationCylinderFrame U).trans
    (UnitaryMatrices.toFullProjectionIso (loopUnitaryCylinder U))

private def loopSphereLowerIso
    (U : C(CircleOne, UnitaryMatrices N)) :
    ProjectionIso (lowerRestriction (loopSphereProjection U))
      (fullFamily Lower N) where
  hom y := lowerRotationFrameHom U y
  continuous_hom := (lowerRotationFrameHom U).continuous
  adjoint_mul y := by
    obtain ⟨x, rfl⟩ := lowerHalfCylinderMap_surjective y
    rw [lowerRotationFrameHom_map, loopSphereProjection_lower_map]
    exact (loopRotationCylinderFrame U).adjoint_mul (x.1.2, x.1.1)
  mul_adjoint y := by
    obtain ⟨x, rfl⟩ := lowerHalfCylinderMap_surjective y
    rw [lowerRotationFrameHom_map, fullFamily_apply]
    simpa only [fullFamily_apply] using
      (loopRotationCylinderFrame U).mul_adjoint (x.1.2, x.1.1)

private def loopSphereUpperIso
    (U : C(CircleOne, UnitaryMatrices N)) :
    ProjectionIso (upperRestriction (loopSphereProjection U))
      (fullFamily Upper N) where
  hom y := upperRotationFrameHom U y
  continuous_hom := (upperRotationFrameHom U).continuous
  adjoint_mul y := by
    obtain ⟨x, rfl⟩ := upperHalfCylinderMap_surjective y
    rw [upperRotationFrameHom_map, loopSphereProjection_upper_map]
    exact (upperRotationCylinderFrame U).adjoint_mul (x.1.2, x.1.1)
  mul_adjoint y := by
    obtain ⟨x, rfl⟩ := upperHalfCylinderMap_surjective y
    rw [upperRotationFrameHom_map, fullFamily_apply]
    have h := (upperRotationCylinderFrame U).mul_adjoint (x.1.2, x.1.1)
    change ((U x.1.2).1 * (loopRotationCylinderFrame U).hom (x.1.2, x.1.1)) *
      ((U x.1.2).1 * (loopRotationCylinderFrame U).hom (x.1.2, x.1.1))ᴴ =
      fullFamily (CircleOne × unitInterval) N (x.1.2, x.1.1) at h
    simpa only [fullFamily_apply] using h

private def lowerEquatorHalfCylinder (u : CircleOne) : LowerHalfCylinder :=
  ⟨(StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, u), le_refl _⟩

private def upperEquatorHalfCylinder (u : CircleOne) : UpperHalfCylinder :=
  ⟨(StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, u), le_refl _⟩

private theorem lowerHalfCylinderMap_equator (u : CircleOne) :
    lowerHalfCylinderMap (lowerEquatorHalfCylinder u) = circleToLower u := rfl

private theorem upperHalfCylinderMap_equator (u : CircleOne) :
    upperHalfCylinderMap (upperEquatorHalfCylinder u) = circleToUpper u := rfl

private theorem loopSphereTransition
    (U : C(CircleOne, UnitaryMatrices N)) (u : CircleOne) :
    (loopSphereLowerIso U).hom (circleToLower u) *
      ((loopSphereUpperIso U).hom (circleToUpper u))ᴴ =
      ((U u).1)ᴴ := by
  rw [← lowerHalfCylinderMap_equator u, ← upperHalfCylinderMap_equator u]
  change lowerRotationFrameHom U (lowerHalfCylinderMap (lowerEquatorHalfCylinder u)) *
    (upperRotationFrameHom U (upperHalfCylinderMap (upperEquatorHalfCylinder u)))ᴴ =
      (U u).1ᴴ
  rw [lowerRotationFrameHom_map, upperRotationFrameHom_map]
  let F := (loopRotationCylinderFrame U).hom
    (u, StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime)
  have hF : F * Fᴴ = 1 := by
    simpa only [F, fullFamily_apply] using
      (loopRotationCylinderFrame U).mul_adjoint
        (u, StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime)
  change F * ((U u).1 * F)ᴴ = ((U u).1)ᴴ
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hF, Matrix.one_mul]

theorem blockDirectSum_fullZero
    {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : ProjectionFamily X (Fin m)) :
    p.blockDirectSum (fullFamily X 0) = p := by
  apply ProjectionFamily.ext
  intro x
  rw [ProjectionFamily.blockDirectSum_apply, fullFamily_apply]
  change StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (p x)
    (1 : Matrix (Fin 0) (Fin 0) ℂ) = p x
  rw [show (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 from Subsingleton.elim _ _]
  exact StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum_zero_right (p x)

/-- The explicit loop model has genuine upper and lower frames with no
full stabilizer. -/
def loopSphereAlignedClutching
    (U : C(CircleOne, UnitaryMatrices N)) :
    AlignedClutching (loopSphereProjection U) N 0 where
  upper := {
    hom := (loopSphereUpperIso U).hom
    continuous_hom := (loopSphereUpperIso U).continuous_hom
    adjoint_mul y := by
      rw [blockDirectSum_fullZero]
      exact (loopSphereUpperIso U).adjoint_mul y
    mul_adjoint y := by
      exact (loopSphereUpperIso U).mul_adjoint y
  }
  lower := {
    hom := (loopSphereLowerIso U).hom
    continuous_hom := (loopSphereLowerIso U).continuous_hom
    adjoint_mul y := by
      rw [blockDirectSum_fullZero]
      exact (loopSphereLowerIso U).adjoint_mul y
    mul_adjoint y := by
      exact (loopSphereLowerIso U).mul_adjoint y
  }

private theorem loopSphereAlignedClutching_upper_hom
    (U : C(CircleOne, UnitaryMatrices N)) (y : Upper) :
    (loopSphereAlignedClutching U).upper.hom y =
      (loopSphereUpperIso U).hom y := by
  simp [loopSphereAlignedClutching]

private theorem loopSphereAlignedClutching_lower_hom
    (U : C(CircleOne, UnitaryMatrices N)) (y : Lower) :
    (loopSphereAlignedClutching U).lower.hom y =
      (loopSphereLowerIso U).hom y := by
  simp [loopSphereAlignedClutching]

theorem loopSphereAlignedClutching_unitaryLoop
    (U : C(CircleOne, UnitaryMatrices N)) (u : CircleOne) :
    ((loopSphereAlignedClutching U).unitaryLoop u).1 = ((U u).1)ᴴ := by
  change (loopSphereAlignedClutching U).lower.hom (circleToLower u) *
    ((loopSphereAlignedClutching U).upper.hom (circleToUpper u))ᴴ = _
  rw [loopSphereAlignedClutching_upper_hom, loopSphereAlignedClutching_lower_hom]
  exact loopSphereTransition U u

/-- Pointwise adjoint of an actual finite unitary circle map. -/
def unitaryAdjointLoop
    (U : C(CircleOne, UnitaryMatrices N)) :
    C(CircleOne, UnitaryMatrices N) := by
  refine ⟨fun u => ⟨(U u).1ᴴ, ?_⟩, ?_⟩
  · constructor
    · simpa only [Matrix.conjTranspose_conjTranspose] using (U u).2.2
    · simpa only [Matrix.conjTranspose_conjTranspose] using (U u).2.1
  · apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp U.continuous).matrix_conjTranspose

/-- Every finite unitary loop occurs exactly as the actual hemisphere
transition of a finite projection on the literal Euclidean S². -/
theorem loopSphereAlignedClutching_realizes_unitaryLoop
    (U : C(CircleOne, UnitaryMatrices N)) :
    (loopSphereAlignedClutching (unitaryAdjointLoop U)).unitaryLoop = U := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  rw [loopSphereAlignedClutching_unitaryLoop]
  exact Matrix.conjTranspose_conjTranspose _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
