module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Permuting the variables of curried three-variable maps

* `permC`, `permS : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)`: the cyclic permutation `(x, y, z) ↦ (y, z, x)` and
  the transposition `(x, y, z) ↦ (y, x, z)` of variables;
* `restr3`: for a curried map `G : L ⟶ Fun(L, Fun(L, E))` on `L = L(A, W)`, the restriction
  `N A ⟶ Fun(N A, Fun(N A, E))` along `ℓ` in all three variables.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
 StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

section Strict

variable {X Y E : SSet.{u}}

/-- `(z, (y, x)) ↦ (x, (z, y))`: the cyclic permutation `(x, y, z) ↦ (y, z, x)` of variables. -/
abbrev permC (X : SSet.{u}) : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _))

/-- `(z, (y, x)) ↦ (z, (x, y))`: the transposition `(x, y, z) ↦ (y, x, z)` of variables. -/
abbrev permS (X : SSet.{u}) : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) :=
  lift (fst _ _) (lift (snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _))

end Strict

section Restr

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]
  (E : SSet.{max u v}) [E.Quasicategory]

/-- The restriction in all three variables of a curried map on `L`. -/
abbrev restr3 (G : LL W ⟶ Fun (LL W) (Fun (LL W) E)) : nerve A ⟶ Fun (nerve A) (Fun (nerve A) E) :=
  ell W ≫ G ≫ JInv.pre (Fun (LL W) E) (ell W) ≫ JInv.post (JInv.pre E (ell W)) (nerve A)

variable {W E}

end Restr

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
