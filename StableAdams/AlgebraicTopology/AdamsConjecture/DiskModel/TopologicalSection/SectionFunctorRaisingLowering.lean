module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RaisingLoweringMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.SectionFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.KificationNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData

/-!
# The assembled rigid squares of the rigid realization identification of the actual `WtopGL` sections

For `S ⊆ T` in the rigid category, `raiseφW` / `lowerφW` are the realized rigid-nerve maps of the rigid inclusion and
retraction in `Wtop`'s vocabulary, so that `(WtopGL n I).map (incl h) = Sing (map raiseφW)` and
`(WtopGL n I).map (retr h) = Sing (map lowerφW)` by unfolding. With `rigidRealLeg_raise/_lower`:

* **`WtopGL_raise_sq`**, **`WtopGL_lower_sq`**: `(WtopGL n I).map (incl h) ≫ isoW_T = isoW_S ≫ Sing (raiseΦ)` and the
  lowering analogue, written with the actual section maps of `WtopGL` and `isoW`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.ArithmeticFractureSquare.PathModels
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {n : ℕ} (I : Vec n)

/-- The realized rigid inclusion in `Wtop`'s vocabulary. -/
abbrev raiseφWGL {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    Zan (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz S.carrier)).obj ⟶
      Zan (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz T.carrier)).obj :=
  Functor.whiskerRight ((rigidNerveC lftC (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) (vecI I)).map (incl h)).hom ptFunctor

/-- The realized rigid retraction in `Wtop`'s vocabulary. -/
abbrev lowerφWGL {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    Zan (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz S.carrier)).obj ⟶
      Zan (rigC fixedDGL lftC (lft_hR fixedDGL goodFactors_DGL) (vecI I) (nz T.carrier)).obj :=
  Functor.whiskerRight ((rigidNerveC lftC (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) (vecI I)).map (retr h)).hom ptFunctor

theorem legGLW_raise {S T : RS n} (h : S.carrier ⊆ T.carrier) (x) :
    legGLW I T (StableAdams.SimplicialSpaceRealization.kmap (raiseφWGL I h) x) = raiseΦ I h (legGLW I S x) := by
  rw [raiseφWGL, rigidNerveC_incl lftC (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) (vecI I) h]
  exact rigidRealLeg_raise dglBlock dglGroupConds (vecI I) (basepointFixed_DGL SpecC) (fun _ _ => realizedDGL_vui _)
    realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _) (isClosedHEP_one_MJ dglBlock dglGroupConds (vecI I) euclid_DGL) (nz_mono h) x

theorem legGLW_lower {S T : RS n} (h : T.carrier ⊆ S.carrier) (x) :
    legGLW I T (StableAdams.SimplicialSpaceRealization.kmap (lowerφWGL I h) x) = lowerΦ I h (legGLW I S x) := by
  rw [lowerφWGL, rigidNerveC_retr lftC (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) (vecI I) h]
  exact rigidRealLeg_lower dglBlock dglGroupConds (vecI I) (basepointFixed_DGL SpecC) (fun _ _ => realizedDGL_vui _)
    realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _) (isClosedHEP_one_MJ dglBlock dglGroupConds (vecI I) euclid_DGL) (nz_mono h) x

/-- **The assembled raising square on the actual sections.** -/
theorem WtopGL_raise_sq {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (WtopGL n I).map (incl h) ≫ (glIsoW I T).hom = (glIsoW I S).hom ≫ TopCat.toSSet.map (TopCat.ofHom (raiseΦ I h)) :=
  kifyIso_square (raiseφWGL I h) (legGLW I S) (legGLW I T) (raiseΦ I h) (legGLW_raise I h)

/-- **The assembled lowering square on the actual sections.** -/
theorem WtopGL_lower_sq {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    (WtopGL n I).map (retr h) ≫ (glIsoW I T).hom = (glIsoW I S).hom ≫ TopCat.toSSet.map (TopCat.ofHom (lowerΦ I h)) :=
  kifyIso_square (lowerφWGL I h) (legGLW I S) (legGLW I T) (lowerΦ I h) (legGLW_lower I h)

end StableAdams.ArithmeticFractureSquare.ModP.Et
