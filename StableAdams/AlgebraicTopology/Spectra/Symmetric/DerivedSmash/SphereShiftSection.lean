module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.UniversalProperty
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakTransformationFamily
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.SecondVariableSection
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Uniqueness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functors out of the full localization are determined by their restriction

**`jHom_of_restrict`**: two functors `a, b : L(A, W) ⟶ D` (any quasicategory `D`) with
`ℓ ≫ a ≃ ℓ ≫ b` are `J`-homotopic (the restriction is a categorical equivalence). The auxiliary
`outer_res_eqRel`: the chosen inverse of the restriction, evaluated at the restriction of a
functor, is equivalent to it.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u w

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

section Generic

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- The inverse of the restriction, evaluated at the restriction of a functor, is equivalent to it. -/
lemma outer_res_eqRel (D : SSet.{max u v}) [D.Quasicategory] (c : LL W ⟶ D) :
    EqRel (Fun (LL W) D) ((Classical.choose (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP W D)).app _
      ((resL W D).app _ (CTest.toV c))) (CTest.toV c) := by
  obtain ⟨⟨Ho⟩, -⟩ := Classical.choose_spec (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP W D)
  let y : (Δ[0] : SSet.{max u v}) ⟶ Fun (LL W) D := SSet.yonedaEquiv.symm (CTest.toV c)
  refine eqRel_cast (eqRel_map (evalAt (pt0.{max u v})) (eqRel_of_jHomotopy (CTest.JHomotopy.pre Ho y)))
    ?_ ?_
  · rw [evalAt_eq_lift, lift_toV, ← SSet.yonedaEquiv_comp, Category.id_comp]
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [evalAt_eq_lift, lift_toV, ← SSet.yonedaEquiv_comp, Category.id_comp, Category.comp_id,
      Equiv.apply_symm_apply]

/-- **Functors out of the full localization are determined by their restriction**, up to
`J`-homotopy. -/
theorem jHom_of_restrict {D : SSet.{max u v}} [D.Quasicategory] (a b : LL W ⟶ D)
    (h : Nonempty (JHomotopy (ell W ≫ a) (ell W ≫ b))) : Nonempty (JHomotopy a b) := by
  have hres : ∀ c : LL W ⟶ D, ((resL W D).app _ (CTest.toV c)).1 = CTest.toV (ell W ≫ c) := fun c => by
    change (JInv.pre D (ell W)).app _ (CTest.toV c) = _
    exact StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_toV (ell W) c
  have hB : EqRel (markedFun (nerve A) (markN W) D : SSet.{max u v})
      ((resL W D).app _ (CTest.toV a)) ((resL W D).app _ (CTest.toV b)) := by
    refine eqRel_full (CTest.isFull_marked _ _ _) _ _ ?_
    rw [hres, hres]
    exact eqRel_of_jHomotopy h.some
  have hC := eqRel_map (Classical.choose (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP W D)) hB
  exact jHom_of_eqRel (eqRel_trans_fun (eqRel_trans_fun (eqRel_symm_fun (outer_res_eqRel W D a)) hC)
    (outer_res_eqRel W D b))

end Generic

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
