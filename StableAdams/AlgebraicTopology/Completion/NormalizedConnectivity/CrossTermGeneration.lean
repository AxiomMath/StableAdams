module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.SharpRange
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.SecondMatchingFiber

@[expose] public section

/-!
# The inclusion of the normalized Moore complex on homology

`isIso_homologyMap_inclusionOfMoore`: for a simplicial `R`-module `X`, the inclusion of the
normalized Moore complex into the alternating face map complex induces an isomorphism on homology
in every degree.
-/

open CategoryTheory AlgebraicTopology Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
 StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

section Transfer

variable {R : Type u} [CommRing R]

lemma isIso_homologyMap_inclusionOfMoore (X : SimplicialObject (ModuleCat.{u} R)) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app X) k) :=
  (quasiIsoAt_iff_isIso_homologyMap _ k).1
    ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := X)).quasiIso_hom.quasiIsoAt k)

end Transfer

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
