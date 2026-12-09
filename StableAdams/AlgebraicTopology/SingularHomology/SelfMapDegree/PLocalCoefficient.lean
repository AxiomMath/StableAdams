module

public import StableAdams.RingTheory.Localization.AtPrime.IntModelRingEquiv
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.Conjugation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.SuspendedPowerMapDegree.PLocalCoefficient

noncomputable section

namespace StableAdams.RankOneFiberDegree

theorem homologyMap_liftedPLocal_scalar (p : ℕ) [Fact p.Prime] (k s : ℕ)
    {Z : SSet.{1}} (f : Z ⟶ Z)
    (h : SSet.homologyMap f (sourceCoeff p) k = s • 𝟙 _) :
    SSet.homologyMap f (targetCoeff p) k = (s : ℤ) • 𝟙 _ := by
  have e := homologyIso_naturality p f k
  rw [h, (coeffFunctor p).map_nsmul, CategoryTheory.Functor.map_id] at e
  apply (cancel_epi (homologyIso p Z k).hom).1
  rw [← e, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul, Category.comp_id, natCast_zsmul]

theorem frameLabel_liftedPLocal_scalar (p : ℕ) [Fact p.Prime] (k s : ℕ)
    {X F : TopCat.{1}} (forward : X ⟶ F) (inverse : F ⟶ X)
    (f : F ⟶ F) (label : X ⟶ X)
    (hlabel : label = forward ≫ f ≫ inverse)
    (hInv : (forward ≫ inverse).hom.Homotopy (𝟙 X : X ⟶ X).hom)
    (hScalar : nH (StableAdams.ArithmeticFractureSquare.SerreLocal.RP.{1} p) k (TopCat.toSSet.map f) = s • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map label) (targetCoeff p) k = (s : ℤ) • 𝟙 _ :=
  homologyMap_liftedPLocal_scalar p k s (TopCat.toSSet.map label)
    (frameLabel_homologyMap_nsmul (StableAdams.ArithmeticFractureSquare.SerreLocal.RP.{1} p) k s
      forward inverse f label hlabel hInv hScalar)

end StableAdams.RankOneFiberDegree
