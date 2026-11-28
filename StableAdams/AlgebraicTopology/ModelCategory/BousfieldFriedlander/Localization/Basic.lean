module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Rectification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Conventions: `Q`-local classes and the arrow category

* `QLocalData C` packages, for a proper model
  category `C` (`ProperModelDerivedPullback.IsLeftProper`, `ProperModelDerivedPullback.IsRightProper`), chosen functorial factorizations,
  a functor `Q : C ⥤ C` and a natural transformation `η : 𝟭 ⟶ Q`. The classes are
  `W_Q(f) ↔ W(Q f)` (`WQ`) and `Fib_Q = (Cof ∩ W_Q)^{rlp}` (`FibQ`); an object is *local* when
  `η_X` is old weak (`IsLocal`, no reflector property); the separate hypotheses (A4)
  (`A4`: `Q` preserves old weak maps), (A5) (`A5`: `Q η_X` and `η_{Q X}` are old weak) and (A6)
  (`A6`: `W_Q` is preserved by pullback along `Fib_Q` and by pushout along old cofibrations) are
  predicates, imposed only where stated. Homotopy cartesian squares are those of the old derived
  pullback convention (`IsHomotopyCartesian`). No multiplication on `Q`, equality of the two
  iterated units, or finite-limit preservation is part of the data.
* `FiniteArrow C`, the arrow category with
  componentwise composition, componentwise weak equivalences and fibrations, and cofibrations
  `(a₀, a₁) : i ⟶ j` with `a₀` and `A₁ ⊔_{A₀} B₀ ⟶ B₁` old cofibrations
  (`arrowCofibrations`). No model assertion is included.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

/-! ### `Q`-local model class conventions -/

/-- Chosen functorial factorizations, a functor `Q : C ⥤ C` and a natural transformation
`η : 𝟭 ⟶ Q` on a proper model category `C`. -/
structure QLocalData (C : Type u) [Category.{v} C] [ModelCategory C] [IsLeftProper C]
    [IsRightProper C] where
  /-- chosen functorial (cofibration, trivial fibration) factorizations -/
  factCof : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)
  /-- chosen functorial (trivial cofibration, fibration) factorizations -/
  factTrivCof : FunctorialFactorizationData (trivialCofibrations C) (fibrations C)
  /-- the functor `Q` -/
  Q : C ⥤ C
  /-- the natural transformation `η : 1 ⟶ Q` -/
  η : 𝟭 C ⟶ Q

namespace QLocalData

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

/-- `W_Q(f) ↔ W(Q f)`. -/
def WQ : MorphismProperty C := fun _ _ f => weakEquivalences C (D.Q.map f)

/-- `Fib_Q = (Cof ∩ W_Q)^{rlp}`. -/
def FibQ : MorphismProperty C := (cofibrations C ⊓ D.WQ).rlp

/-- An object is *local* when `η_X : X ⟶ Q X` is an old weak equivalence. -/
def IsLocal (X : C) : Prop := weakEquivalences C (D.η.app X)

/-- (A4): `Q` preserves old weak maps. -/
def A4 : Prop := ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f → weakEquivalences C (D.Q.map f)

/-- (A5): `Q η_X` and `η_{Q X}` are old weak for every `X`. -/
def A5 : Prop := ∀ X : C,
  weakEquivalences C (D.Q.map (D.η.app X)) ∧ weakEquivalences C (D.η.app (D.Q.obj X))

/-- (A6): `W_Q` is preserved by pullback along `Fib_Q` and by pushout along old cofibrations. -/
def A6 : Prop :=
  (∀ ⦃P X Y B : C⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ B⦄ ⦃g : Y ⟶ B⦄,
    IsPullback fst snd f g → D.WQ f → D.FibQ g → D.WQ snd) ∧
  (∀ ⦃A B X P : C⦄ ⦃t : A ⟶ B⦄ ⦃l : A ⟶ X⦄ ⦃r : B ⟶ P⦄ ⦃b : X ⟶ P⦄,
    IsPushout t l r b → D.WQ t → cofibrations C l → D.WQ b)

/-- Homotopy cartesian squares: the old derived-pullback convention. -/
def IsHomotopyCartesian {A B E P : C} (a : A ⟶ E) (b : B ⟶ E) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) : Prop :=
  ProperModelDerivedPullback.IsHomotopyCartesian D.factTrivCof a b pa pb w

end QLocalData

/-! ### The arrow category -/

/-- `Arr(C)`: maps of `C` as objects, strictly commuting squares as morphisms. -/
def FiniteArrow (C : Type u) [Category.{v} C] : Type (max u v) := Arrow C

variable {C : Type u} [Category.{v} C] [ModelCategory C]

instance : Category (FiniteArrow C) := inferInstanceAs (Category (Arrow C))

/-- Componentwise weak equivalences. -/
def arrowWeakEquivalences : MorphismProperty (FiniteArrow C) := fun _ _ φ =>
  weakEquivalences C (Arrow.leftFunc.map φ) ∧ weakEquivalences C (Arrow.rightFunc.map φ)

/-- Componentwise fibrations. -/
def arrowFibrations : MorphismProperty (FiniteArrow C) := fun _ _ φ =>
  fibrations C (Arrow.leftFunc.map φ) ∧ fibrations C (Arrow.rightFunc.map φ)

/-- The induced map `A₁ ⊔_{A₀} B₀ ⟶ B₁` of a square `(a₀, a₁) : (i : A₀ ⟶ A₁) ⟶ (j : B₀ ⟶ B₁)`,
with components `a₁` and `j`. -/
noncomputable def arrowLatch {i j : FiniteArrow C} (φ : i ⟶ j) :
    pushout (Arrow.hom i) (Arrow.leftFunc.map φ) ⟶ (Arrow.rightFunc.obj j) :=
  pushout.desc (Arrow.rightFunc.map φ) (Arrow.hom j) (Arrow.w φ).symm

/-- Cofibrations: `a₀` and `A₁ ⊔_{A₀} B₀ ⟶ B₁` are old cofibrations. -/
def arrowCofibrations : MorphismProperty (FiniteArrow C) := fun _ _ φ =>
  cofibrations C (Arrow.leftFunc.map φ) ∧ cofibrations C (arrowLatch φ)

instance : CategoryWithWeakEquivalences (FiniteArrow C) := ⟨arrowWeakEquivalences⟩
instance : CategoryWithFibrations (FiniteArrow C) := ⟨arrowFibrations⟩
instance : CategoryWithCofibrations (FiniteArrow C) := ⟨arrowCofibrations⟩

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
