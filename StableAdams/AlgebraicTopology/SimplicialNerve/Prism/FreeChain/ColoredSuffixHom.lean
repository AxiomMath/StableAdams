module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.PureSuffixHom
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.PureSuffixHom
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable {O : Type 1} [EnrichedCategory SSet.{0} O] {n : ℕ}
private abbrev HomS (A B : O) := EnrichedCategory.Hom (V := SSet.{0}) A B
private abbrev PathS (a b : Binerve.T.{0} n) := EnrichedCategory.Hom (V := SSet.{0}) a b
open private Z from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.PureSuffixHom

private def pairComp {K : SSet.{0}} {A B C : O} (f : K ⟶ HomS A B) (g : K ⟶ HomS B C) :
    K ⟶ HomS A C := lift f g ≫ eComp SSet.{0} A B C

private abbrev compAt {A B C : O} {U : SimplexCategoryᵒᵖ} (f : (HomS A B).obj U)
    (g : (HomS B C).obj U) := (eComp SSet.{0} A B C).app U (f,g)

private theorem compAt_assoc {A B C D : O} {U : SimplexCategoryᵒᵖ} (f : (HomS A B).obj U)
    (g : (HomS B C).obj U) (h : (HomS C D).obj U) : compAt (compAt f g) h = compAt f (compAt g h) := by
  obtain ⟨⟨p⟩⟩ := U
  exact Category.assoc (W := (⟨A⟩ : Lvl O p)) (X := ⟨B⟩) (Y := ⟨C⟩) (Z := ⟨D⟩) f g h

private theorem pairComp_target {K L T : SSet.{0}} {A B C D : O}
    (μ : K ⊗ L ⟶ T) (f : T ⟶ HomS A B) (g : T ⟶ HomS B D)
    (f₁ : K ⟶ HomS A B) (g₁ : K ⟶ HomS B C) (g₂ : L ⟶ HomS C D)
    (hf : μ ≫ f = fst K L ≫ f₁)
    (hg : μ ≫ g = (g₁ ⊗ₘ g₂) ≫ eComp SSet.{0} B C D) :
    μ ≫ pairComp f g = (pairComp f₁ g₁ ⊗ₘ g₂) ≫ eComp SSet.{0} A C D := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  have e₁ : f.app U (μ.app U w) = f₁.app U w.1 := ConcreteCategory.congr_hom (NatTrans.congr_app hf U) w
  have e₂ : g.app U (μ.app U w) = compAt (g₁.app U w.1) (g₂.app U w.2) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg U) w
  change compAt (f.app U (μ.app U w)) (g.app U (μ.app U w)) =
    compAt (compAt (f₁.app U w.1) (g₁.app U w.1)) (g₂.app U w.2)
  rw [e₁,e₂,compAt_assoc]

def mayCotensorMixedSuffixHom (X : ComposableArrows (Lvl O n) n) {A : O} (a b : Binerve.T.{0} n)
    (r : Fin (n+1)) (ha : a.as.down ≤ r) (hb : r ≤ b.as.down) (crossing : PathS a b ⟶ HomS A (Z X r)) :
    PathS a b ⟶ HomS A (Z X b.as.down) :=
  pairComp crossing (mayCotensorPureSuffix X a b r ha hb)

end StableAdams.EvenPicardSpectrum.MayRectification
