module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.EnrichedComposition
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Multiplicativity
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.EvaluationSourceAction

@[expose] public section

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
set_option backward.isDefEq.respectTransparency false

open private freeComp from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.EnrichedComposition
private theorem app_pair {K L M : SSet.{0}} {f g : K ⊗ L ⟶ M} (h : f = g)
    {U : SimplexCategoryᵒᵖ} (x : K.obj U) (y : L.obj U) : f.app U (x,y) = g.app U (x,y) := by subst g; rfl

private theorem free_lcomp {q : ℕ} (A B D : PtSSet.{0})
    (f : (((Lfree 0).obj A) ⟶[SSet.{0}] ((Lfree 0).obj B)) _⦋q⦌)
    (g : (((Lfree 0).obj B) ⟶[SSet.{0}] ((Lfree 0).obj D)) _⦋q⦌) :
    lcomp q (O := NativeCofSpectrum) (a := asCofSpectrum A) (b := asCofSpectrum B) (c := asCofSpectrum D) f g =
    (eComp SSet.{0} ((Lfree 0).obj A) ((Lfree 0).obj B) ((Lfree 0).obj D)).app (op ⦋q⦌) (f,g) :=
  app_pair (K := (Lfree 0).obj A ⟶[SSet.{0}] (Lfree 0).obj B)
    (L := (Lfree 0).obj B ⟶[SSet.{0}] (Lfree 0).obj D)
    (M := (Lfree 0).obj A ⟶[SSet.{0}] (Lfree 0).obj D)
    (f := eComp SSet.{0} (C := NativeCofSpectrum) (asCofSpectrum A) (asCofSpectrum B) (asCofSpectrum D))
    (g := eComp SSet.{0} ((Lfree 0).obj A) ((Lfree 0).obj B) ((Lfree 0).obj D))
    (freeComp A B D) f g

private theorem full_arrow {A B : NativeCofSpectrum} (f : A ⟶ B) :
    eHomEquiv SSet.{0} (C := NativeCofSpectrum) f = eHomEquiv SSet.{0} (C := SymmetricSpectrum) f.hom := rfl

private theorem free_map {A B : PtSSet.{0}} (f : A ⟶ B) :
    (asCofSpectrumMap f).hom = (Lfree 0).map f := rfl

private theorem transfer_arrow {A B : NativeCofSpectrum} {V W : SymmetricSpectrum}
    (ha : A.obj = V) (hb : B.obj = W) (f : A ⟶ B) (g : V ⟶ W) (hf : HEq f.hom g) :
    HEq (eHomEquiv SSet.{0} (C := NativeCofSpectrum) f) (eHomEquiv SSet.{0} (C := SymmetricSpectrum) g) := by
  subst V W
  have h := eq_of_heq hf
  subst g
  rfl

set_option maxHeartbeats 900000 in
private theorem free_arrow {A B : PtSSet.{0}} (f : A ⟶ B) :
    eHomEquiv SSet.{0} (C := NativeCofSpectrum) (asCofSpectrumMap f) =
      eHomEquiv SSet.{0} (C := SymmetricSpectrum) ((Lfree 0).map f) :=
  eq_of_heq (transfer_arrow (A := asCofSpectrum A) (B := asCofSpectrum B)
    (V := (Lfree 0).obj A) (W := (Lfree 0).obj B) rfl rfl
    (asCofSpectrumMap f) ((Lfree 0).map f) (heq_of_eq (free_map f)))

set_option maxHeartbeats 1000000 in
theorem nativeSpectrumEvaluation_sourceAction_native {K L : SSet.{0}} (i : K ⟶ L) {A B : PtSSet.{0}}
    (f : smash (plus.obj L) A ⟶ B) (q : ℕ) (t : K _⦋q⦌) :
    lcomp q (O := NativeCofSpectrum) (a := asCofSpectrum (ptCotensor L A)) (b := asCofSpectrum A) (c := asCofSpectrum B)
      ((nativeSpectrumCotensorEvaluation L A).app (op ⦋q⦌) (i.app (op ⦋q⦌) t))
      ((nativeSpectrumFamily f).app (op ⦋q⦌) (i.app (op ⦋q⦌) t)) =
    lcomp q (O := NativeCofSpectrum) (a := asCofSpectrum (ptCotensor L A)) (b := asCofSpectrum (ptCotensor K B)) (c := asCofSpectrum B)
      ((eHomEquiv SSet.{0} (C := NativeCofSpectrum) (asCofSpectrumMap (cotensorPostAction f ≫ cotensorRestriction i B))).app (op ⦋q⦌) PUnit.unit)
      ((nativeSpectrumCotensorEvaluation K B).app (op ⦋q⦌) t) := by
  rw [free_lcomp (ptCotensor L A) A B _ _, free_lcomp (ptCotensor L A) (ptCotensor K B) B _ _,
    free_arrow (cotensorPostAction f ≫ cotensorRestriction i B)]
  exact nativeSpectrumEvaluation_sourceAction_app i f (op ⦋q⦌) t

end StableAdams.EvenPicardSpectrum.MayRectification
