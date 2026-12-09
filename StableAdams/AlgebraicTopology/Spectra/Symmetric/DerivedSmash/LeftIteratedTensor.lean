module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.WeakEquivalenceClass
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.SecondVariableSection
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Uniqueness
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Currying and the two-variable restriction of the descended tensor

* generic: `curry_post` (postcomposition of a currying, a strict identity) and `curry_jHom`
  (currying respects `J`-homotopies);
* for every `CofW` class `W` (`W_Ω`, `W_{J_p}`), `PhiW W = derivedTensorLW W : L ⟶ Fun(L, L)` is
  the chosen descended derived tensor `Φ`, and **`phi_restrict`**: its two-variable restriction
  `ℓ ≫ Φ ≫ ℓ^*` is `J`-homotopic to `cur1 W dT`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

section Strict

variable {K K' X E E' E'' : SSet.{u}}

/-- Postcomposition of a currying. -/
lemma curry_post (G : K ⊗ X ⟶ E) (φ : E ⟶ E') : curryM G ≫ JInv.post φ K = curryM (G ≫ φ) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change ((K ◁ SSet.yonedaEquiv.symm x) ≫ G) ≫ φ = (K ◁ SSet.yonedaEquiv.symm x) ≫ G ≫ φ
  rw [Category.assoc]

/-- **Currying respects `J`-homotopies.** -/
lemma curry_jHom {a b : K ⊗ X ⟶ E} (H : JHomotopy a b) : Nonempty (JHomotopy (curryM a) (curryM b)) := by
  have key : ∀ i : Fin 2, K ◁ lift (𝟙 X) (SSet.const (jVertex i)) ≫ (α_ K X J.{u}).inv =
      lift (𝟙 (K ⊗ X)) (SSet.const (jVertex i)) := fun i => by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp [SSet.comp_const]
  refine ⟨⟨curryM ((α_ K X J.{u}).inv ≫ H.H), ?_, ?_⟩⟩
  · rw [curryM_comp, ← Category.assoc, key 0, H.h₀]
  · rw [curryM_comp, ← Category.assoc, key 1, H.h₁]

end Strict

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

/-- The chosen descended derived tensor `Φ`. -/
abbrev PhiW : LL W ⟶ Fun (LL W) (LL W) := derivedTensorLW W

/-- Two-variable restriction of `Φ`: `ℓ ≫ Φ ≫ ℓ^* ≃ cur1 dT`. -/
theorem phi_restrict :
    Nonempty (JHomotopy (ell W ≫ PhiW W ≫ JInv.pre (LL W) (ell W)) (cur1 W dT)) := by
  obtain ⟨H1⟩ := descF_restrict_outer (dT_relW W)
  exact jHom_trans ⟨CTest.JHomotopy.post H1 (JInv.pre (LL W) (ell W))⟩ (descF_restrict_inner (dT_relW W))

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
