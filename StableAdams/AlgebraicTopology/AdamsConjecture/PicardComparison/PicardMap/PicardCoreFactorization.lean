module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def sphereMayOperatorBarPicardOver (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    Over.mk (mayOperatorBarFirstProjection (singularLocalTwoSphere p)) ⟶
      Over.mk (picardCoreProjection p) := by
  let X := singularLocalTwoSphere p
  let f := mayOperatorBarSpectrumOverBase X p h
  exact picardLiftOver (presentation p) (monoidalPresentation p)
    (mayOperatorBarFirstProjection X) f.left
    (mayOperatorBarSpectrumOverBase_coCartesian X p h)
    (originalJ_nativeMay_vertexPredicate p h) (Over.w f)

def sphereMayOperatorBarToPicard (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    PicardGamma.gamma (mayOperatorBarFirstProjection (singularLocalTwoSphere p)) ⟶ picardGamma p :=
  mapOfTotal p _ (sphereMayOperatorBarPicardOver p h)

theorem sphereMayOperatorBarPicardOver_inclusion (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    (sphereMayOperatorBarPicardOver p h).left ≫ InvertiblePresentation.inclusion (presentation p)
      (monoidalPresentation p) = (mayOperatorBarSpectrumOverBase (singularLocalTwoSphere p) p h).left :=
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
