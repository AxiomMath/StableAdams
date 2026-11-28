module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.NormalizedHomology
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

universe u

namespace StableAdams.SuspendedPowerMapDegree

def normalizedCoefficientHomologyIso (R : Type u) [CommRing R] (X : SSet.{u}) (n : ℕ) :
    SSet.homology (C := ModuleCat.{u} R) X (ModuleCat.of R R) n ≅ NH R n X :=
  asIso (HomologicalComplex.homologyMap (X.toNormalizedChainComplex (ModuleCat.of R R)) n)

theorem normalizedCoefficientHomologyIso_natural (R : Type u) [CommRing R]
    {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap f (ModuleCat.of R R) n ≫
        (normalizedCoefficientHomologyIso R Y n).hom =
      (normalizedCoefficientHomologyIso R X n).hom ≫ nH R n f := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun g ↦ HomologicalComplex.homologyMap g n)
    (SSet.toNormalizedChainComplex_normalizedChainComplexMap f (ModuleCat.of R R)).symm

theorem normalized_homology_scalar (R : Type u) [CommRing R]
    {X : SSet.{u}} (f : X ⟶ X) (n k : ℕ)
    (hf : SSet.homologyMap f (ModuleCat.of R R) n = k • 𝟙 _) :
    nH R n f = k • 𝟙 _ := by
  let e := normalizedCoefficientHomologyIso R X n
  apply (cancel_epi e.hom).1
  calc
    e.hom ≫ nH R n f = SSet.homologyMap f (ModuleCat.of R R) n ≫ e.hom :=
      (normalizedCoefficientHomologyIso_natural R f n).symm
    _ = e.hom ≫ (k • 𝟙 _) := by rw [hf]; simp

end StableAdams.SuspendedPowerMapDegree
