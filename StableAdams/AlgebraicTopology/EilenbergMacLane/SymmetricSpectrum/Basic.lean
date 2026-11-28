module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
import all StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Defs

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped DayFunctor

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

variable (R : Type) [CommRing R]

def coefficientFunctor : FiniteBijection ⥤ PointedSSet.{0} :=
  SymmetricSequence.sphere.functor ⋙ simplicialLinearize (R := R)

instance coefficientFunctorLax : (coefficientFunctor R).LaxMonoidal :=
  inferInstanceAs (SymmetricSequence.sphere.functor ⋙ simplicialLinearize (R := R)).LaxMonoidal

instance coefficientFunctorBraided : (coefficientFunctor R).LaxBraided :=
  inferInstanceAs (SymmetricSequence.sphere.functor ⋙ simplicialLinearize (R := R)).LaxBraided

abbrev coefficientSequence : SymmetricSequence := DayFunctor.mk (coefficientFunctor R)

instance coefficientSequenceMonObj : MonObj (coefficientSequence R) :=
  DayFunctor.monObj _

@[no_expose] instance coefficientSequenceComm : IsCommMonObj (coefficientSequence R) :=
  DayFunctor.isCommMonObj (coefficientSequence R)

def sphereGeneratorNat : SymmetricSequence.sphere.functor ⟶ (coefficientSequence R).functor :=
  SymmetricSequence.sphere.functor.rightUnitor.inv ≫
    Functor.whiskerLeft SymmetricSequence.sphere.functor simplicialGenerator

instance sphereGeneratorNatMonoidal : (sphereGeneratorNat R).IsMonoidal := by
  change NatTrans.IsMonoidal (SymmetricSequence.sphere.functor.rightUnitor.inv ≫
    Functor.whiskerLeft SymmetricSequence.sphere.functor (simplicialGenerator (R := R)))
  infer_instance

def sphereGenerator : SymmetricSequence.sphere ⟶ coefficientSequence R :=
  ⟨sphereGeneratorNat R⟩

instance sphereGeneratorIsMonHom : IsMonHom (sphereGenerator R) := by
  have : NatTrans.IsMonoidal (sphereGenerator R).natTrans := sphereGeneratorNatMonoidal R
  exact DayFunctor.isMonHom (sphereGenerator R)

def coefficientSpectrum : SymmetricSpectrum :=
  (Mod.comap (sphereGenerator R)).obj (Mod.regular (coefficientSequence R))

theorem coefficientSpectrum_X : (coefficientSpectrum R).X = coefficientSequence R := rfl

theorem sphereGenerator_simplex (k : FiniteBijection) (n : SimplexCategoryᵒᵖ)
    (x : (SymmetricSequence.sphere.functor.obj k).right.obj n) :
    ((sphereGenerator R).natTrans.app k).right.app n x =
      e (X := pointedLevel (SymmetricSequence.sphere.functor.obj k) n) x := rfl

theorem coefficient_mul_restrict (k l : FiniteBijection) :
    (DayFunctor.η (coefficientSequence R) (coefficientSequence R)).app (k, l) ≫
      (MonObj.mul : coefficientSequence R ⊗ coefficientSequence R ⟶
        coefficientSequence R).natTrans.app (k ⊗ l) =
      Functor.LaxMonoidal.μ (coefficientFunctor R) k l :=
  DayFunctor.η_app_comp_mul_natTrans_app (coefficientSequence R) k l

end StableAdams.EilenbergMacLaneRingSpectrum
