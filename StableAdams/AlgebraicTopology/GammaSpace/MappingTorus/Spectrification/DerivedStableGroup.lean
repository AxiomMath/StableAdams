module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.OrdinaryCylinder
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizer
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable groups of the actual spectral-derived Segal cylinder

The ordinary Γ comparison and the actual augmentation/collapse roof induce
additive equivalences in every stable degree. Provenance: fracture-adams.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.HomotopyCoequalizerCylinder WalkingParallelPair WalkingParallelPairHom
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B : GammaSpace.{u}} (f : B ⟶ B) (n : ℤ)
local notation "X" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable)
  (𝟙 B.nabla) (GammaSpace.nablaMap f)
local notation "r" => StableAdams.SequentialDerivedCoequalizer.augmentation.app X
local notation "A" => StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X
local notation "Q" => StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X
local notation "c" => endomorphismComparison f

/-- The literal stable-group isomorphism induced by the original comparison and actual weak roof. -/
def endomorphismDerivedStableIso :
    (GammaSpace.nabla (gammaCylinder (𝟙 B) f)).stableHomotopyGroup n ≅
      (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj X).stableHomotopyGroup n := by
  have ha : IsIso (stableHomotopyGroupMap A n) := StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_weak X n
  have hq : IsIso (stableHomotopyGroupMap Q n) := StableAdams.SequentialDerivedCoequalizer.collapsedCylinder_weak X n
  exact ((stableFunctor n).mapIso (asIso c)).symm ≪≫
    (asIso (stableHomotopyGroupMap A n)).symm ≪≫ asIso (stableHomotopyGroupMap Q n)

/-- The whole original cylinder group is additively equivalent to the actual derived group. -/
def endomorphismDerivedStableEquiv :
    (GammaSpace.nabla (gammaCylinder (𝟙 B) f)).stableHomotopyGroup n ≃+
      (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj X).stableHomotopyGroup n :=
  (endomorphismDerivedStableIso f n).addCommGroupIsoToAddEquiv

/-- The actual augmentation/comparison roof computes the stable-group transport. -/
theorem endomorphismDerivedStableIso_roof :
    stableHomotopyGroupMap A n ≫ stableHomotopyGroupMap c n ≫ (endomorphismDerivedStableIso f n).hom =
      stableHomotopyGroupMap Q n := by
  have ha : IsIso (stableHomotopyGroupMap A n) := StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_weak X n
  have hq : IsIso (stableHomotopyGroupMap Q n) := StableAdams.SequentialDerivedCoequalizer.collapsedCylinder_weak X n
  change (asIso (stableHomotopyGroupMap A n)).hom ≫
    (((stableFunctor n).mapIso (asIso c)).hom ≫
      (((stableFunctor n).mapIso (asIso c)).inv ≫
        ((asIso (stableHomotopyGroupMap A n)).inv ≫ (asIso (stableHomotopyGroupMap Q n)).hom))) = _
  exact (congrArg ((asIso (stableHomotopyGroupMap A n)).hom ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
    (Iso.hom_inv_id_assoc _ _)

variable {C : GammaSpace.{u}} (j : B ⟶ C) (hj : f ≫ j = j)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
