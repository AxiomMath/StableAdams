module

public import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Picard.PLocal.FamilyEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev F4Core (p : ℕ) := K (Pp p) (hmP p)

private abbrev foldFam (D V : CofSp) := (pushA fold2).obj (pairFam D V)

private abbrev foldRightEdge (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V) :=
  StableAdams.ConnectiveComplexKTheory.EvenSphere.famEdge p ((pushA fold2).map (pairRightMap D U V f))

private theorem double_whisker_weak {C : Type*} [Category C] [MonoidalCategory C]
    (W : MorphismProperty C)
    (tensor : ∀ {A B X Y : C} (a : A ⟶ B) (b : X ⟶ Y), W a → W b → W (a ⊗ₘ b))
    (D : C) {U V : C} (f : U ⟶ V) (hf : W f)
    (hd : W (𝟙 D)) (hu : W (𝟙 (𝟙_ C))) : W (D ◁ (f ▷ 𝟙_ C)) := by
  rw [← tensorHom_id, ← id_tensorHom]
  exact tensor _ _ hd (tensor _ _ hf hu)

private theorem weak_of_eq {C : Type*} [Category C] (W : MorphismProperty C)
    {A B : C} {g g' : A ⟶ B} (e : g = g') : W g' → W g := by
  cases e
  exact id

set_option backward.isDefEq.respectTransparency false in
theorem foldedRightEdge_isEquiv (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V)
    (hf : WCW (WJp p) f) : IsEquivEdge (foldRightEdge p D f) := by
  let g := (pushA fold2).map (pairRightMap D U V f)
  have hg : W1 p g := by
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change WCW (WJp p) ((fib1 (C := CofSp)).map g)
    have hS : WCW (WJp p) (𝟙 (𝟙_ CofSp)) := WCW_iso _ _ (by infer_instance)
    have hD : WCW (WJp p) (𝟙 D) := WCW_iso _ _ (by infer_instance)
    have hw : WCW (WJp p) (D ◁ (f ▷ 𝟙_ CofSp)) :=
      double_whisker_weak (WCW (WJp p)) (fun a b ↦ WCW_tensor (WJp p) a b) D f hf hD hS
    exact weak_of_eq (WCW (WJp p)) (fold_pairRightMap D U V f) hw
  change IsEquivEdge (((nerve.edgeMk g).map (StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.ell (W1 p))).map (fibreIso p).inv)
  exact isEquivEdge_map (fibreIso p).inv (ell_isEquivEdge g hg)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
