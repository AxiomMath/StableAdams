module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.ChangeOfRings
import all StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ZeroMorphisms
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic

@[expose] public section

/-!
# The actual scalar multiplication on the coefficient spectrum `HA`
-/

open CategoryTheory MonoidalCategory Simplicial
open scoped DayFunctor

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.EilenbergMacLaneRingSpectrum

variable {R : Type} [CommRing R] (r : R)

/-- **Levelwise scalar multiplication** `r • −` on the actual simplicial linearization. -/
def simplicialScalarNat : simplicialLinearize (R := R) ⟶ simplicialLinearize (R := R) where
  app X := Under.homMk
    { app n := ↾(fun a : Lmod R (pointedLevel X n) => r • a)
      naturality n m θ := by
        ext a
        exact (map_smul (Lmap ((PointedSSet.toSimplicialPointed.obj X).map θ)) r
          (show Lmod R (pointedLevel X n) from a)).symm }
    (by
      ext n x
      change r • (0 : Lmod R (pointedLevel X n)) = 0
      exact smul_zero r)
  naturality X Y f := by
    ext n a
    exact (map_smul (Lmap ((PointedSSet.toSimplicialPointed.map f).app n)) r
      (show Lmod R (pointedLevel X n) from a)).symm

theorem simplicialScalarNat_apply (X : PointedSSet.{0}) (n : SimplexCategoryᵒᵖ) (a : Lmod R (pointedLevel X n)) :
    ((simplicialScalarNat r).app X).right.app n a = r • a := rfl

/-- **The pairing is linear in its second variable.** -/
theorem pair_scalar_right (X Y : PointedSSet.{0}) :
    (simplicialLinearize (R := R)).obj X ◁ (simplicialScalarNat r).app Y ≫ simplicialPair (R := R) X Y =
      simplicialPair X Y ≫ (simplicialScalarNat r).app (X ⊗ Y) := by
  apply PointedSSet.tensor_ext
  intro n a b
  exact map_smul (pair (R := R) (pointedLevel X n) (pointedLevel Y n) a) r
    (show Lmod R (pointedLevel Y n) from b)

theorem mu_scalar_right (X Y : PointedSSet.{0}) :
    (simplicialLinearize (R := R)).obj X ◁ (simplicialScalarNat r).app Y ≫
        Functor.LaxMonoidal.μ (simplicialLinearize (R := R)) X Y =
      Functor.LaxMonoidal.μ (simplicialLinearize (R := R)) X Y ≫ (simplicialScalarNat r).app (X ⊗ Y) :=
  pair_scalar_right r X Y

/-- **The scalar endomorphism of the coefficient sequence.** -/
def scalarDay : coefficientSequence R ⟶ coefficientSequence R :=
  ⟨Functor.whiskerLeft SymmetricSequence.sphere.functor (simplicialScalarNat r)⟩

theorem scalarDay_app (k : FiniteBijection) :
    (scalarDay r).natTrans.app k = (simplicialScalarNat r).app (SymmetricSequence.sphere.functor.obj k) := rfl

theorem comp_mu_scalar_right {C : Type*} [Category C] [MonoidalCategory C] (F : C ⥤ PointedSSet.{0})
    [F.LaxMonoidal] (x y : C) :
    (F ⋙ simplicialLinearize (R := R)).obj x ◁ (simplicialScalarNat r).app (F.obj y) ≫
        Functor.LaxMonoidal.μ (F ⋙ simplicialLinearize (R := R)) x y =
      Functor.LaxMonoidal.μ (F ⋙ simplicialLinearize (R := R)) x y ≫ (simplicialScalarNat r).app (F.obj (x ⊗ y)) := by
  rw [Functor.LaxMonoidal.comp_μ, ← Category.assoc]
  erw [mu_scalar_right]
  rw [Category.assoc, Category.assoc, (simplicialScalarNat r).naturality]

/-- The coefficient-functor tensorator is linear in its second variable. -/
theorem coefficientMu_scalar_right (x y : FiniteBijection) :
    (coefficientFunctor R).obj x ◁ (scalarDay r).natTrans.app y ≫ Functor.LaxMonoidal.μ (coefficientFunctor R) x y =
      Functor.LaxMonoidal.μ (coefficientFunctor R) x y ≫ (scalarDay r).natTrans.app (x ⊗ y) :=
  comp_mu_scalar_right r SymmetricSequence.sphere.functor x y

/-- **The scalar endomorphism is linear for the left `coefficientSequence`-action.** -/
theorem scalarDay_mul :
    (coefficientSequence R ◁ scalarDay r) ≫ (MonObj.mul : coefficientSequence R ⊗ coefficientSequence R ⟶ _) =
      MonObj.mul ≫ scalarDay r := by
  apply DayFunctor.tensor_hom_ext
  intro x y
  rw [DayFunctor.comp_natTrans, DayFunctor.comp_natTrans, NatTrans.comp_app, NatTrans.comp_app,
    DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc, DayFunctor.η_app_comp_mul_natTrans_app,
    DayFunctor.η_app_comp_mul_natTrans_app_assoc]
  exact coefficientMu_scalar_right r x y

/-- **Multiplication by `r` as an endomorphism of the regular `coefficientSequence`-module.** -/
def multSeq : Mod.regular (coefficientSequence R) ⟶ Mod.regular (coefficientSequence R) :=
  StableAdams.SectionedFibrationClassification.SymSp.ModLim.homMk _ (scalarDay r) (scalarDay_mul r).symm

/-- **Multiplication by `r` on the actual coefficient spectrum `HA`**, a map of symmetric spectra. -/
def multSp : coefficientSpectrum R ⟶ coefficientSpectrum R :=
  (Mod.comap (sphereGenerator R)).map (multSeq r)

theorem multSp_hom : (multSp r).hom = scalarDay r := rfl

/-- **Change of coefficients is semilinear for the scalar maps**: `φ_* ∘ (r •) = (φ r •) ∘ φ_*`. -/
theorem multSp_change {S : Type} [CommRing S] (φ : R →+* S) :
    multSp r ≫ coefficientSpectrumMap φ = coefficientSpectrumMap φ ≫ multSp (φ r) := by
  apply Mod.hom_ext
  apply DayFunctor.hom_ext
  ext k n a
  exact (coefficientMap φ _).map_smulₛₗ r a

open StableAdams.SectionedFibrationClassification.SymSp.RelSmash in
/-- **`multSp r` is a map of `HA`-modules**: it commutes with the actual (relative-smash) multiplication of `HA`. -/
theorem multSp_linear :
    (MonObj.mul : coefficientSpectrum R ⊗ coefficientSpectrum R ⟶ _) ≫ multSp r =
      (coefficientSpectrum R ◁ multSp r) ≫ MonObj.mul := by
  apply Mod.hom_ext
  apply relπ_hom_ext (R := SymmetricSequence.sphere)
  change relπ _ _ _ ≫ (MonObj.mul (X := coefficientSpectrum R)).hom ≫ (multSp r).hom =
    relπ _ _ _ ≫ (coefficientSpectrum R ◁ multSp r).hom ≫ (MonObj.mul (X := coefficientSpectrum R)).hom
  rw [← Category.assoc, coefficientSpectrum_mul, relπ_whiskerLeft_assoc, coefficientSpectrum_mul, multSp_hom]
  exact (scalarDay_mul r).symm

open StableAdams.IntervalObjectMappingCone StableAdams.SectionedFibrationClassification.SymSp.Sub StableAdams.SectionedFibrationClassification.SymSp.ProjLevel in
/-- **Multiplication by zero is the zero map.** -/
theorem multSp_zero : multSp (0 : R) = 0 :=
  eq_zero_of_pt _ fun _ _ x => zero_smul R (show Lmod R _ from x)

variable (p : ℕ) [Fact p.Prime]

open StableAdams.IntervalObjectMappingCone in
/-- **The quotient annihilates multiplication by `p`, strictly**: `HR --p--> HR --q--> Hk` is zero. -/
theorem multP_quotient : multSp (StableAdams.ArithmeticFractureSquare.PLocal.pR p) ≫ coefficientQuotient p = 0 := by
  rw [coefficientQuotient, multSp_change, residueHom_p, multSp_zero, Limits.comp_zero]

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
