module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Defs

@[expose] public section

/-!
# Existing-definition inputs for symmetric spectra

Uses only the symmetric spectra of
`StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra`, adapted from Tau Ceti (revision da4d8dc4).
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor

/-- `SymmetricSequence` is the Day-functor type from finite bijections to pointed simplicial
sets (universe polymorphic). -/
theorem symmetricSequence_eq_dayFunctor :
    SymmetricSequence.{u} = (FiniteBijection ⊛⥤ PointedSSet.{u}) := rfl

/-- The sphere abbreviation is the Day functor of the circle's smash-power functor. -/
theorem sphere_eq :
    SymmetricSequence.sphere = DayFunctor.mk (PointedSSet.smashPowFunctor PointedSSet.circle) :=
  rfl

/-- `SymmetricSpectrum` is the category of modules over the sphere (universe zero). -/
theorem symmetricSpectrum_eq :
    SymmetricSpectrum = Mod SymmetricSequence.{0} SymmetricSequence.sphere := rfl

/-- The sphere's Day multiplication restricted along the Day unit is the smash-power
monoidal multiplication `μ` of the circle's smash-power functor. -/
theorem sphere_mul_restrict (k l : FiniteBijection) :
    (DayFunctor.η SymmetricSequence.sphere SymmetricSequence.sphere).app (k, l) ≫
        (MonObj.mul : SymmetricSequence.sphere ⊗ SymmetricSequence.sphere ⟶
          SymmetricSequence.sphere).natTrans.app (k ⊗ l) =
      Functor.LaxMonoidal.μ (PointedSSet.smashPowFunctor PointedSSet.circle) k l :=
  DayFunctor.η_app_comp_mul_natTrans_app (F := SymmetricSequence.sphere) k l

/-- The sphere's unit restricted along `ν` is the smash-power monoidal unit `ε`. -/
theorem sphere_one_restrict :
    DayFunctor.ν FiniteBijection PointedSSet.{0} ≫
        (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.sphere).natTrans.app
          (𝟙_ FiniteBijection) =
      Functor.LaxMonoidal.ε (PointedSSet.smashPowFunctor PointedSSet.circle) :=
  DayFunctor.ν_comp_one_natTrans_app (F := SymmetricSequence.sphere)

end StableAdams.SectionedFibrationClassification.SymSp
