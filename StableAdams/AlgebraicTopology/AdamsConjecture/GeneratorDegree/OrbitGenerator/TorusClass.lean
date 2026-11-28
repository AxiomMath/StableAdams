module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.BarOrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Classifier
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtensionLoopClass
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.InvariantLoopClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.ZigzagOrbitMap

@[expose] public section

/-!
# The stable class of a mapping-torus loop

Kitchloo, proof of Theorem 5.11: the generator of `π₁` of the mapping
torus is the cylinder coordinate closed by a path from `ψ^q x` to `x`.

`torusClass f x c` is the stable class, in the strict Γ-cylinder of `f`, of the mapping-torus loop
of a point `x` of the zero space of `B.nabla` and a path `c` from `f x` to `x`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.SectionedFibrationClassification.CBar StableAdams.PLocalStableAdamsConjecture.LeftLegTrace StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

/-- The stable class of the mapping-torus loop of `(x, c)` in the strict Γ-cylinder of `f`. -/
def torusClass {B : GammaSpace.{1}} (f : B ⟶ B) (x : realizedZero (B.nabla : Spectrum.{1}))
    (c : Path (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f).f 0)) x) x) :
    (gammaCylinder (𝟙 B) f).nabla.stableHomotopyGroup 1 :=
  stableHomotopyGroupMap (endomorphismComparison f) 1
    (stableTrace (parallelCylinder (𝟙 B.nabla) (GammaSpace.nablaMap f))
      ((ClosedMappingTorus.loop
        (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f).f 0))) x c).map
        (ClosedMappingTorus.spectrumCompare (GammaSpace.nablaMap f)).continuous))

variable {B₀ B₁ B₂ C : GammaSpace.{1}}
  (f₀ : B₀ ⟶ B₀) (f₁ : B₁ ⟶ B₁) (f₂ : B₂ ⟶ B₂) (e₀ : B₀ ⟶ B₁) (e₂ : B₂ ⟶ B₁)
  (h₀ : f₀ ≫ e₀ = e₀ ≫ f₁) (h₂ : f₂ ≫ e₂ = e₂ ≫ f₁) (j : B₂ ⟶ C) (hj : f₂ ≫ j = j)
  (hw : IsStableWeakEquivalence (derivedFunctor.map (pairMap f₂ f₁ e₂ h₂)))

end StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
