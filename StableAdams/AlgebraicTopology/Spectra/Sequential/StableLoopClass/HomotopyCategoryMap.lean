module

public import Mathlib.CategoryTheory.Localization.Predicate
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open scoped Topology

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

abbrev stableQ := RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q

private theorem stableFunctor_inverts (n : ℤ) :
    RelativeCategoryHammocks.stableWeakEquivalences.{1}.IsInvertedBy (Spectrum.stableFunctor n) :=
  fun _ _ _f hf => hf n

def stableGroupHo (n : ℤ) :
    RelativeCategoryHammocks.stableWeakEquivalences.{1}.Localization ⥤ AddCommGrpCat.{1} :=
  Localization.lift _ (stableFunctor_inverts n) stableQ

def stableGroupHoFac (n : ℤ) : stableQ ⋙ stableGroupHo n ≅ Spectrum.stableFunctor n :=
  Localization.fac _ (stableFunctor_inverts n) stableQ

def stableHomotopyGroupHoMap (n : ℤ) {E F : Spectrum.{1}} (f : stableQ.obj E ⟶ stableQ.obj F) :
    E.stableHomotopyGroup n ⟶ F.stableHomotopyGroup n :=
  (stableGroupHoFac n).inv.app E ≫ (stableGroupHo n).map f ≫ (stableGroupHoFac n).hom.app F

theorem stableHomotopyGroupHoMap_comp (n : ℤ) {E F G : Spectrum.{1}}
    (f : stableQ.obj E ⟶ stableQ.obj F) (g : stableQ.obj F ⟶ stableQ.obj G) :
    stableHomotopyGroupHoMap n (f ≫ g) = stableHomotopyGroupHoMap n f ≫ stableHomotopyGroupHoMap n g := by
  let e := (stableGroupHoFac n).app E
  let d := (stableGroupHoFac n).app F
  let k := (stableGroupHoFac n).app G
  change e.inv ≫ (stableGroupHo n).map (f ≫ g) ≫ k.hom =
    (e.inv ≫ (stableGroupHo n).map f ≫ d.hom) ≫ d.inv ≫ (stableGroupHo n).map g ≫ k.hom
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

theorem stableHomotopyGroupHoMap_ofSpectrumMap (n : ℤ) {E F : Spectrum.{1}} (f : E ⟶ F) :
    stableHomotopyGroupHoMap n (stableQ.map f) = stableHomotopyGroupMap f n := by
  have h := (stableGroupHoFac n).hom.naturality f
  change (stableGroupHo n).map (stableQ.map f) ≫ (stableGroupHoFac n).hom.app F =
    (stableGroupHoFac n).hom.app E ≫ stableHomotopyGroupMap f n at h
  exact (congrArg ((stableGroupHoFac n).inv.app E ≫ ·) h).trans (Iso.inv_hom_id_app_assoc _ _ _)

theorem stableHomotopyGroupHoMap_roof (n : ℤ) {D E F : Spectrum.{1}}
    (left : D ⟶ E) (right : D ⟶ F) (hl : IsStableWeakEquivalence left) :
    stableHomotopyGroupMap left n ≫ stableHomotopyGroupHoMap n
      ((Localization.isoOfHom stableQ RelativeCategoryHammocks.stableWeakEquivalences left hl).inv ≫ stableQ.map right) =
        stableHomotopyGroupMap right n := by
  rw [← stableHomotopyGroupHoMap_ofSpectrumMap n left, ← stableHomotopyGroupHoMap_comp]
  have h : stableQ.map left ≫
      ((Localization.isoOfHom stableQ RelativeCategoryHammocks.stableWeakEquivalences left hl).inv ≫ stableQ.map right) =
        stableQ.map right :=
    Iso.hom_inv_id_assoc (Localization.isoOfHom stableQ RelativeCategoryHammocks.stableWeakEquivalences left hl)
      (stableQ.map right)
  exact (congrArg (stableHomotopyGroupHoMap n) h).trans (stableHomotopyGroupHoMap_ofSpectrumMap n right)

def suspPiOneZero (E : Spectrum.{1}) :
    HomotopyGroup (Fin 1) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0) →*
      HomotopyGroup (Fin 2) (SSet.toTop.obj (toSSet.obj (E.E 1))) (E.rb 1) where
  toFun := E.suspMap 0 1
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply Quotient.sound
    have h : E.suspLoop 0 1 GenLoop.const = GenLoop.const := by
      apply Subtype.ext
      exact ContinuousMap.ext fun t => E.realStruct_base 0 _
    rw [h]
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    have h₀ := @HomotopyGroup.mul_spec (Fin 1) _ _ (E.rb 0) _ _ 0 a b
    have h₁ := @HomotopyGroup.mul_spec (Fin 2) _ _ (E.rb 1) _ _ 0
      (E.suspLoop 0 1 a) (E.suspLoop 0 1 b)
    exact (congrArg (E.suspMap 0 1) h₀).trans
      ((congrArg (Quotient.mk _) (E.suspLoop_transAt 0 0 b a)).trans h₁.symm)

def stablePiOneFromZero (E : Spectrum.{1}) :
    Additive (HomotopyGroup (Fin 1) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) →+
      E.stableHomotopyGroup 1 :=
  (colimit.ι (E.stableDiagram 1) 0).hom.comp (suspPiOneZero E).toAdditive

theorem stablePiOneFromZero_bijective {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum) :
    Function.Bijective (stablePiOneFromZero E) :=
  (OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum hE 1 0).comp
    (RelativeCategoryHammocks.bijective_suspMap hE 0 0)

def stablePiOneZeroEquiv {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum) :
    Additive (HomotopyGroup (Fin 1) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) ≃+
      E.stableHomotopyGroup 1 :=
  AddEquiv.ofBijective (stablePiOneFromZero E) (stablePiOneFromZero_bijective hE)

def stableFundamentalGroupZeroEquiv {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum) :
    Additive (FundamentalGroup (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) ≃+
      E.stableHomotopyGroup 1 :=
  (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toAdditive).trans (stablePiOneZeroEquiv hE)

end StableAdams.PLocalStableAdamsConjecture
