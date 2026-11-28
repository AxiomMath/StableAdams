module

public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.CoefficientChange
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
import all StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

universe u
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

def simplicialCoefficientNat :
    simplicialLinearize (R := R) ⟶ simplicialLinearize (R := S) where
  app X := Under.homMk
    { app n := ↾(coefficientMap φ (pointedLevel X n))
      naturality n m θ := by
        ext a
        exact coefficientMap_natural φ ((PointedSSet.toSimplicialPointed.obj X).map θ) a }
    (by
      ext n x
      change coefficientMap φ (pointedLevel X n) 0 = 0
      exact map_zero _)
  naturality X Y f := by
    ext n a
    exact coefficientMap_natural φ ((PointedSSet.toSimplicialPointed.map f).app n) a

@[no_expose] instance simplicialCoefficientNatMonoidal : (simplicialCoefficientNat φ).IsMonoidal where
  unit := by
    ext n x
    exact coefficientMap_e φ (pointedLevel (𝟙_ PointedSSet) n) x
  tensor X Y := by
    apply PointedSSet.tensor_ext
    intro n a b
    exact coefficientMap_pair φ (pointedLevel X n) (pointedLevel Y n) a b

theorem simplicialCoefficientNat_generator (X : PointedSSet.{u}) :
    (simplicialGenerator (R := R)).app X ≫ (simplicialCoefficientNat φ).app X =
      (simplicialGenerator (R := S)).app X := by
  ext n x
  exact coefficientMap_e φ (pointedLevel X n) x

end StableAdams.EilenbergMacLaneRingSpectrum
