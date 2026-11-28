module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.FreePair
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.DegreewiseFactorization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The marking `𝔖 N W ⊆ 𝔖 N C`

For `X : Cat.{u, u}` and `W` multiplicative, `WC X W` is the wide subcategory of `W`-arrows and
`iW : N(WC) ⟶ N C` the nerve of its inclusion: a monomorphism (`iW_mono`), bijective on vertices
(`iW_surj0`). Then:

* `markN X W = markL iW _`: the degreewise marking of `𝔖 N C` by `𝔖 N W`;
* `markN_row`: its degreewise row evaluations are weak (free pairs, `markL_row`);
* `markN_eW`: the edge letters of the marked simplices are marked.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **The wide subcategory of `W`-arrows**, as an object of `Cat`. -/
abbrev WC : Cat.{u, u} := Cat.of (WideSubcategory W)

/-- The inclusion functor. -/
abbrev wIncl : WideSubcategory W ⥤ (X : Type u) := wideSubcategoryInclusion W

/-- **`N W ⟶ N C`.** -/
abbrev iW : nerve (WC X W) ⟶ nerve X := nerveMap (wIncl X W)

lemma wsub_heq {a a' b b' : WideSubcategory W} (ha : a = a') (hb : b = b') (f : a ⟶ b)
    (g : a' ⟶ b') (h : HEq f.1 g.1) : HEq f g := by
  subst ha hb
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := eq_of_heq h
  rfl

lemma whisker_incl_inj {J : Type*} [Category J] {F G : J ⥤ WideSubcategory W}
    (h : F ⋙ wIncl X W = G ⋙ wIncl X W) : F = G := by
  have hobj : ∀ k, F.obj k = G.obj k := fun k =>
    calc F.obj k = ⟨(F.obj k).obj⟩ := rfl
      _ = ⟨(G.obj k).obj⟩ := congrArg WideSubcategory.mk (Functor.congr_obj h k)
      _ = G.obj k := rfl
  exact CategoryTheory.Functor.hext hobj fun a b f =>
    wsub_heq X W (hobj a) (hobj b) _ _ (Functor.hcongr_hom h f)

instance iW_mono : Mono (iW X W) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro F G h
  exact whisker_incl_inj X W h

lemma iW_surj0 : Function.Surjective ((iW X W).app (op ⦋0⦌)) := fun v =>
  ⟨ComposableArrows.mk₀ (⟨v.obj 0⟩ : WideSubcategory W), ComposableArrows.ext₀ rfl⟩

/-- **The marking `𝔖 N W ⊆ 𝔖 N C`.** -/
def markN : StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord.DegMarking (RigS (nerve X)) := markL (iW X W) (iW_surj0 X W)

theorem markN_row (q : ℕ) (x y : StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.Deg (RigS (nerve X)) q) :
    SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE.evMap ((markN X W).U q) x y) :=
  markL_row (iW_surj0 X W) q x y

variable {X W} in
/-- The `W`-edge of a marked simplex, as a simplex of `N W`. -/
def wW (w : WIdx X W) : (nerve (WC X W)) _⦋1⦌ :=
  ComposableArrows.mk₁ (⟨(w.1 : ComposableArrows X 1).hom, w.2⟩ :
    (⟨(w.1 : ComposableArrows X 1).left⟩ : WideSubcategory W) ⟶ ⟨(w.1 : ComposableArrows X 1).right⟩)

variable {X W} in
lemma iW_wW (w : WIdx X W) : (iW X W).app _ (wW w) = w.1 := by
  refine Eq.trans ?_ (ComposableArrows.mk₁_hom (w.1 : ComposableArrows X 1))
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (Category.comp_id _).symm.trans (Category.id_comp _).symm

variable {X W} in
/-- **The edge letters of the marked simplices are marked.** -/
theorem markN_eW (w : WIdx X W) : (markN X W).U 0 (eW w) := by
  change ∀ bd ∈ nfl (gen (⟨⟨1, w.1, StandardLocalizationComparison.CohNerve.t0, StandardLocalizationComparison.CohNerve.t1, StandardLocalizationComparison.CohNerve.p01⟩,
    rfl, rfl⟩ : @Quiver.Hom (Q (nerve X) 0) _ _ _)), InL (iW X W) bd
  have key : ∀ (σ : (nerve X) _⦋1⦌) (hσ : (iW X W).app _ (wW w) = σ),
      ∀ bd ∈ nfl (gen (⟨⟨1, σ, StandardLocalizationComparison.CohNerve.t0, StandardLocalizationComparison.CohNerve.t1, StandardLocalizationComparison.CohNerve.p01⟩,
        rfl, rfl⟩ : @Quiver.Hom (Q (nerve X) 0) _ _ _)), InL (iW X W) bd := by
    intro σ hσ
    subst hσ
    exact markLq_gen (q := 0) (wW w) _ _ _ ⟨rfl, rfl⟩
  exact key w.1 (iW_wW w)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
