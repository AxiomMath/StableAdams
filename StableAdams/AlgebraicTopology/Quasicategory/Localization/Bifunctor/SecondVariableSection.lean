module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Descent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyRestriction
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restrictions of the descended bifunctor along the localization maps

For a relative bifunctor `F : (A × B, W × V) ⟶ (C, U)`, with `descF F` the chosen two-variable
descent:

* **`descF_restrict_outer`**: `ℓ_A ≫ descF F ≃ cur2 F` (a `J`-homotopy of maps
  `N A ⟶ Fun(L B, L C)`);
* **`descF_restrict_inner`**: `cur2 F ≫ ℓ_B^* ≃ cur1 F = curry(ℓ_C ∘ N F)` (a `J`-homotopy of maps
  `N A ⟶ Fun(N B, L C)`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

section Generic

variable {A : Type (max u v)} [Category.{v} A] {B : Type (max u v)} [Category.{v} B]
  {C : Type (max u v)} [Category.{v} C]
  {W : MorphismProperty A} {V : MorphismProperty B} {U : MorphismProperty C}
  [W.IsMultiplicative] [V.IsMultiplicative] [U.IsMultiplicative]
  {F : A × B ⥤ C} (hF : W.prod V ≤ U.inverseImage F)

include hF

/-- The vertex of `Δ[0]`. -/
abbrev pt0.{w} : (Δ[0] : SSet.{w}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

omit hF in
lemma whisker_eq.{w} {K K' : SSet.{w}} (f : K' ⟶ K) :
    f ▷ Δ[0] = fst K' Δ[0] ≫ f ≫ lift (𝟙 K) (RelNerve.toPt K) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; exact SSet.stdSimplex.ext₀)

/-- **Restriction of the descended bifunctor along `ℓ_A`** (map level): `ℓ_A ≫ descF F ≃ cur2 F`. -/
theorem descF_restrict_outer : Nonempty (JHomotopy (ell W ≫ descF hF) (cur2 hF)) := by
  obtain ⟨-, ⟨H⟩, -⟩ := bifunctor_descent hF
  let E := Fun (LL V) (LL U)
  let M := markedFun (nerve A) (markN W) E
  let y : (Δ[0] : SSet.{max u v}) ⟶ (M : SSet.{max u v}) := SSet.yonedaEquiv.symm (cur2V hF)
  have h1 := eqRel_of_jHomotopy (CTest.JHomotopy.post H M.ι)
  have h2 := eqRel_map (evalAt (pt0.{max u v})) h1
  have ea : (evalAt pt0.{max u v}).app _ (CTest.toV ((y ≫ outer W V U ≫ resL W E) ≫ M.ι)) =
      CTest.toV (ell W ≫ descF hF) := by
    rw [evalAt_eq_lift, lift_toV, ← SSet.yonedaEquiv_comp, Category.id_comp]
    simp only [SSet.yonedaEquiv_comp]
    change (ell W ▷ Δ[0]) ≫ (descV hF : LL W ⊗ Δ[0] ⟶ E) = _
    rw [whisker_eq]
    rfl
  have eb : (evalAt pt0.{max u v}).app _ (CTest.toV (y ≫ M.ι)) = CTest.toV (cur2 hF) := by
    rw [evalAt_eq_lift, lift_toV, ← SSet.yonedaEquiv_comp, Category.id_comp]
    simp only [SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨e, he⟩ := eqRel_cast h2 ea eb
  obtain ⟨H', -⟩ := StableAdams.GammaSpaceHomotopyTheory.JHomotopyOfEquivalenceEdge.jHomotopy_of_edge_restr _ _ e he
  exact ⟨H'⟩

/-- **Restriction of `cur2` along `ℓ_B`**: `cur2 F ≫ ℓ_B^* ≃ cur1 F = curry(ℓ_C ∘ N F)`. -/
theorem descF_restrict_inner :
    Nonempty (JHomotopy (cur2 hF ≫ JInv.pre (LL U) (ell V)) (cur1 U F)) := by
  obtain ⟨⟨H⟩, -⟩ := bifunctor_descent hF
  exact ⟨jCast (CTest.JHomotopy.post H (markedFun (nerve B) (markN V) (LL U)).ι) rfl rfl⟩

end Generic

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
