module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingSplit
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.SubdivisionVertexEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Multiplicativity
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHomVerticalEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingDegenerateEdge

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite Simplicial SimplicialCategory SSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.SymSp

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private X from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
open private mark onMark from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder
open private dimension from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
open private RankChain prefixFamily bareSplit preChart from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingSplit
open private chartEvaluation degenerateCotensorEvaluation freeEvaluation from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.SubdivisionVertexEvaluation

attribute [local instance] symSimplicial

private abbrev degeneracy := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
private abbrev colour : Fin 2 →o Fin 2 := OrderHom.id
private def gap01 : Gap (0 : Fin 2) 1 := ⟨1, by decide, le_rfl⟩

private theorem comp_congr_left {C : Type*} [Category C] {P Q R : C} {f f' : P ⟶ Q} (g : Q ⟶ R)
    (hf : f = f') : f ≫ g = f' ≫ g := by
  subst hf
  rfl

section

variable (Y : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj Y).obj U)]
  (h : MayOperatorBarGrothLaws Y) (m : ℕ) (c : RankChain Y m 0)

private abbrev d : RankChain Y m 1 := (SimplexCategory.toCat.map degeneracy).toFunctor ⋙ c

/-- At a degenerate one-simplex the whole gap and the split expression have
the same bare cotensor evaluation. The whole gap label is an identity
and the split suffix has length zero. -/
private theorem bareGap_eq_split :
    HEq (nativeMayMixedRankBareGapHom Y m (nativeMayRawRankAction_laws Y m) (d Y m c) colour t0 t1)
      (bareSplit Y m (d Y m c) colour t0 t1 gap01) := by
  let s := (firstVertexMap (selfEqRankSing Y (m + 1))).app (op ⦋1⦌) (d Y m c)
  let F := dimension Y m (d Y m c)
  let t : ULift.{0} (Fin 2) →o Fin 2 := colour.comp OrderHom.id.uliftLeftMap
  let A := maySingularPower (smallPointed Y) (m + 1)
  let L := SSet.stdSimplex.obj (F.obj (op t0.as))
  let constant := ignoreFamilyParameter L A
  have label : prefixFamily Y m (d Y m c) (Fin.zero_le (1 : Fin 2)) = constant :=
    (congrArg (maySingularPowerFamily Y) (nativeMayRankStrictPrefix_degenerate Y (m + 1) c)).trans
      (maySingularPowerFamily_one Y (c.obj 0).objDown.1.unop.len (m + 1))
  have gap := nativeMayMixedRankBareGapHom_degenerateEdge Y m
    (nativeMayRawRankAction_laws Y m) c colour t0 t1
  have evaluation : HEq (nativeMayMixedRankBareEvaluation Y m (d Y m c) colour t0 t1)
      (mayCotensorLabelCrossing F t t0.as t1.as constant) :=
    (congrArg (fun f => mayCotensorPathParameter F t t0.as t1.as ≫ nativeSpectrumFamily f)
      (familyPostEvaluation_ignoreFamilyParameter L A).symm).heq
  have finish := nativeMayMixedRankInterval_last Y (nativeMayRawRankAction_laws Y m) s F t t0 t1
    (by decide) constant
  exact gap.heq.trans (evaluation.trans (finish.symm.heq.trans (congrArg
    (nativeMayMixedRankInterval Y (nativeMayRawRankAction_laws Y m) s F t t0 t1 1 (by decide) le_rfl)
    label.symm).heq))

private theorem gap_eq_split :
    nativeMayMixedRankGapHom Y m h (nativeMayRawRankAction_laws Y m) (d Y m c) colour t0 t1 =
      nativeMayRawRankMixedSplit Y h m (d Y m c) colour t0 t1 gap01 := by
  unfold nativeMayMixedRankGapHom nativeMayRawRankMixedSplit
  exact comp_congr_left _ (eq_of_heq (bareGap_eq_split Y m c))

attribute [local irreducible] eHomEquiv in
private theorem split_eq_degenerateEvaluation :
    nativeMayRawRankMixedSplit Y h m (d Y m c) colour t0 t1 gap01 =
      degenerateCotensorEvaluation Y h c
        (SimplexCategory.const ⦋0⦌ (c.obj 0).objDown.1.unop 0) :=
  nativeMayRawRankMixedSplit_vertical Y h m c

end

private theorem valueHeqOfMapEq {S Z : SSet.{0}} {T : Type} (x : S _⦋0⦌)
    (f g : S ⟶ Z) (same : f = g) (y : T) (read : HEq (g.app (op ⦋0⦌) x) y) :
    HEq (f.app (op ⦋0⦌) x) y := by
  subst g
  exact read

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private theorem splitAtMark_eq_charted :
    nativeMayRawRankMixedSplit (X p) (originalMayStrictLaws p) m (onMark p m) colour t0 t1 gap01 =
      originalMayMarkedDegenerateCotensorEvaluation p m := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  exact (split_eq_degenerateEvaluation (X p) (originalMayStrictLaws p) m (mark p m)).trans
    (congrArg (degenerateCotensorEvaluation (X p) (originalMayStrictLaws p) (mark p m)) h)

private theorem wholeAtMark_eq_charted :
    nativeMayMixedRankGapHom (X p) m (originalMayStrictLaws p) (nativeMayRawRankAction_laws (X p) m)
      (onMark p m) colour t0 t1 = originalMayMarkedDegenerateCotensorEvaluation p m :=
  (gap_eq_split (X p) (originalMayStrictLaws p) m (mark p m)).trans (splitAtMark_eq_charted p m)

/-- The actual charted whole-gap hom reads the marked ordinary cotensor
edge at the single path vertex. -/
theorem originalMayMarkedMixedRankGapHom_atPath :
    HEq ((nativeMayMixedRankGapHom (X p) m (originalMayStrictLaws p)
      (nativeMayRawRankAction_laws (X p) m) (onMark p m) colour t0 t1).app (op ⦋0⦌) p01)
      (((originalMayMarkedCotensorRawEdge p m).map t0 t1).app (op ⦋0⦌) p01) :=
  valueHeqOfMapEq p01 _ _ (wholeAtMark_eq_charted p m) _
    (originalMayMarkedDegenerateCotensorEvaluation_atPath p m)

end StableAdams.EvenPicardSpectrum.MayRectification
