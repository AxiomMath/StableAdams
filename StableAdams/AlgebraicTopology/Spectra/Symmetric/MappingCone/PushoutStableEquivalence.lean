module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.InternalHom
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.PrecompositionFibration
public import StableAdams.CategoryTheory.Monoidal.IntervalObject.InternalHomPushout
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.ComparisonWeakEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
 StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

theorem ev_pre_square (n : ℕ) {A B A' B' : SymmetricSpectrum} (a : A ⟶ B) (a' : A' ⟶ B')
    (f : A ⟶ A') (g : B ⟶ B') (w : a ≫ g = f ≫ a') (Z : SymmetricSpectrum) :
    (levF n).map ((pre a').app Z) ≫ (levF n).map ((pre f).app Z) =
      (levF n).map ((pre g).app Z) ≫ (levF n).map ((pre a).app Z) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← pre_comp, ← pre_comp, w]

theorem rightAdjoint_pullback {C D : Type*} [Category C] [Category D]
    {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    {A B X Y : C} {a : A ⟶ Y} {b : B ⟶ Y} {f : X ⟶ A} {g : X ⟶ B}
    (sq : IsPullback f g a b) : IsPullback (F.map f) (F.map g) (F.map a) (F.map b) := by
  letI : PreservesLimitsOfSize.{0, 0} F := adj.rightAdjoint_preservesLimits
  exact sq.map F

theorem ev_pre_weak (n : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hA : IsCof A) (hB : IsCof B) (hf : WOmega f)
    (Z : SymmetricSpectrum) (hZ : IsFib Z) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((levF n).map ((pre f).app Z))  := by
  have hw : levelW ((pre f).app Z) := pre_levelW (A := B) (A' := A) (Z := Z) hB hA f hf hZ
  exact hw n

theorem ev_pre_fibration (n : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hf : genI.rlp.llp f) (Z : SymmetricSpectrum) (hZ : IsFib Z) :
    SSet.modelCategoryQuillen.J.rlp ((levF n).map ((pre f).app Z)) :=
  ((rlp_genJ_iff _).1 (stable_pre_fibration f hf Z hZ)).1 n

theorem ev_pushout (n : ℕ) {A B C X : SymmetricSpectrum}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ X} {g : C ⟶ X}
    (sq : IsPushout a b f g) (Z : SymmetricSpectrum) :
    IsPullback ((levF n).map ((pre f).app Z)) ((levF n).map ((pre g).app Z))
      ((levF n).map ((pre a).app Z)) ((levF n).map ((pre b).app Z)) :=
  rightAdjoint_pullback (Inj.plusAdj.comp (freeSpectrumAdj n)) (internal_pushout sq Z)

section AcceptedWitness
attribute [local instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory

theorem mapPre_weak_of_pre_level {A B : SymmetricSpectrum} (f : A ⟶ B)
    (Z : SymmetricSpectrum) (h : levelW ((pre f).app Z)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f Z).right := by
  have h0 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (((evSpectrum 0).map ((pre f).app Z)).right) := h 0
  exact mapPre_weak_of_pre (g := f) (W := Z) h0
end AcceptedWitness

theorem weak_of_pre_level {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hA : IsCof A) (hB : IsCof B)
    (hf : ∀ Z : SymmetricSpectrum, IsFib Z → levelW ((pre f).app Z)) : WOmega f := by
  apply (WOmega_iff_of_cof f hA hB).2
  intro Z hZ
  exact mapPre_weak_of_pre_level f Z (hf Z hZ)

theorem pushout_weak_of_cofibrant
    {A B C X A' B' C' X' : SymmetricSpectrum}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ X} {g : C ⟶ X}
    {a' : A' ⟶ B'} {b' : A' ⟶ C'} {f' : B' ⟶ X'} {g' : C' ⟶ X'}
    (sq : IsPushout a b f g) (sq' : IsPushout a' b' f' g')
    (hb : genI.rlp.llp b) (hb' : genI.rlp.llp b')
    (αA : A ⟶ A') (αB : B ⟶ B') (αC : C ⟶ C') (αX : X ⟶ X')
    (wa : a ≫ αB = αA ≫ a') (wb : b ≫ αC = αA ≫ b')
    (wf : f ≫ αX = αB ≫ f') (wg : g ≫ αX = αC ≫ g')
    (hA : IsCof A) (hB : IsCof B) (hC : IsCof C) (hX : IsCof X)
    (hA' : IsCof A') (hB' : IsCof B') (hC' : IsCof C') (hX' : IsCof X')
    (wA : WOmega αA) (wB : WOmega αB) (wC : WOmega αC) : WOmega αX := by
  apply weak_of_pre_level αX hX hX'
  intro Z hZ n
  exact weak_of_strictPullback_comparison
    (ev_pushout n sq' Z) (ev_pushout n sq Z)
    (ev_pre_fibration n b' hb' Z hZ)
    (ev_pre_fibration n b hb Z hZ)
    ((levF n).map ((pre αB).app Z)) ((levF n).map ((pre αC).app Z))
    ((levF n).map ((pre αA).app Z)) ((levF n).map ((pre αX).app Z))
    (ev_pre_square n a a' αA αB wa Z) (ev_pre_square n b b' αA αC wb Z)
    (ev_pre_square n f f' αB αX wf Z)
    (ev_pre_square n g g' αC αX wg Z)
    (ev_pre_weak n αB hB hB' wB Z hZ)
    (ev_pre_weak n αC hC hC' wC Z hZ)
    (ev_pre_weak n αA hA hA' wA Z hZ)

end StableAdams.IntervalObjectMappingCone
