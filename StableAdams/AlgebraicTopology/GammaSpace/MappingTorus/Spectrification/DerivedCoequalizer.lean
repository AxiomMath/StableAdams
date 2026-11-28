module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.OrdinaryCylinder
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizerIso
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The retained Γ interval pushout and the spectral derived coequalizer

The ordinary Segal comparison and the functorial cofibrant spectral replacement
form a localized isomorphism. Its base, full interval, and forward equivariance
are the original maps. Provenance: fracture-adams, reusing StableAdams.SequentialDerivedCoequalizer.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
open WalkingParallelPair WalkingParallelPairHom
noncomputable section
universe u v w
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B : GammaSpace.{u}} (f : B ⟶ B)
  {D : Type v} [Category.{w} D] (L : Spectrum.{u} ⥤ D)
  [L.IsLocalization RelativeCategoryHammocks.stableWeakEquivalences]

local notation "X" => parallelPair (C := Spectrum) (𝟙 B.nabla) (GammaSpace.nablaMap f)
local notation "R" => StableAdams.SequentialDerivedCoequalizer.replacementFunctor.obj X

/-- The actual Γ pushout represents the functorial spectral derived coequalizer after localization. -/
def endomorphismDerivedIso :
    L.obj (GammaSpace.nabla (gammaCylinder (𝟙 B) f)) ≅
      L.obj (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj X) :=
  (L.mapIso (asIso (endomorphismComparison f))).symm ≪≫
    StableAdams.SequentialDerivedCoequalizer.derivedIso X L

/-- Actual forward equivariant maps commute with the spectral-derived comparison on the entire cocone. -/
theorem endomorphismDerivedIso_natural {B' : GammaSpace.{u}} (f' : B' ⟶ B')
    (i : B ⟶ B') (hi : f ≫ i = i ≫ f') :
    L.map (GammaSpace.nablaMap (gammaCylinderMap i i (by simp) hi)) ≫
        (endomorphismDerivedIso f' L).hom =
      (endomorphismDerivedIso f L).hom ≫
        L.map (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.map
          (parallelPairHom (𝟙 B.nabla) (GammaSpace.nablaMap f)
            (𝟙 B'.nabla) (GammaSpace.nablaMap f')
            (GammaSpace.nablaMap i) (GammaSpace.nablaMap i)
            (by simp) (nabla_parallelMap i i hi))) := by
  have hh (A : GammaSpace.{u}) (a : A ⟶ A) :
      L.map (endomorphismComparison a) ≫ (endomorphismDerivedIso a L).hom =
        (StableAdams.SequentialDerivedCoequalizer.derivedIso
          (parallelPair (C := Spectrum.{u}) (𝟙 A.nabla) (GammaSpace.nablaMap a)) L).hom := by
    change (L.mapIso (asIso (endomorphismComparison a))).hom ≫
      ((L.mapIso (asIso (endomorphismComparison a))).inv ≫ _) = _
    exact Iso.hom_inv_id_assoc _ _
  let c := L.mapIso (asIso (endomorphismComparison f))
  apply (cancel_epi c.hom).1
  change L.map (endomorphismComparison f) ≫ _ = L.map (endomorphismComparison f) ≫ _
  rw [← Category.assoc, ← L.map_comp, ← endomorphismComparison_natural f f' i hi,
    L.map_comp, Category.assoc, hh, ← Category.assoc, hh]
  exact StableAdams.SequentialDerivedCoequalizer.derivedIso_natural X L
    (parallelPairHom (𝟙 B.nabla) (GammaSpace.nablaMap f)
      (𝟙 B'.nabla) (GammaSpace.nablaMap f')
      (GammaSpace.nablaMap i) (GammaSpace.nablaMap i)
      (by simp) (nabla_parallelMap i i hi))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
