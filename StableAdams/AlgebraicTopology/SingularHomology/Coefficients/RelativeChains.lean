module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Kification
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative singular chains and the integral unit

The relative chain complex of a pair of simplicial sets is Mathlib's `SSetPair.chainComplex`
(`relChains`); a morphism of pairs commutes with the quotient maps `C(Y) ⟶ C(Y, X)`
(`chainComplexπ_naturality`). `intUnit R : ULift ℤ → R` is the integral unit as a morphism of
coefficient objects in `ModuleCat.{u} ℤ`. For a space `X`, `kSet X A` is a subset `A` of `X`
regarded as a subset of `StableAdams.SectionedFibrationClassification.SingK.kObj X`, the space
with the compactly generated topology.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare.SingularRingPair

open StableAdams.SectionedFibrationClassification.SingK

/-! ### Relative chains -/

section GenericChains

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C] (M : C)

/-- The relative chain complex of a pair: Mathlib's `SSetPair.chainComplex`. -/
noncomputable abbrev relChains (P : SSetPair.{u}) : ChainComplex C ℕ := P.chainComplex M

variable {P P' : SSetPair.{u}} (f : P ⟶ P')

/-- A morphism of pairs commutes with the quotient maps `C(Y) ⟶ C(Y, X)`. -/
@[reassoc]
lemma chainComplexπ_naturality :
    SSet.chainComplexMap f.right M ≫ P'.chainComplexπ M =
      P.chainComplexπ M ≫ SSetPair.chainComplexMap f M :=
  ((SSetPair.chainComplexFunctorπ C).app M).naturality f

end GenericChains

/-- The integral unit `ℤ → R` as a morphism of coefficient objects in `ModuleCat.{u} ℤ`. -/
noncomputable def intUnit (R : Type u) [CommRing R] :
    ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ ModuleCat.of ℤ R :=
  ModuleCat.ofHom ((Int.castRingHom R).toAddMonoidHom.comp
    (AddEquiv.ulift (α := ℤ)).toAddMonoidHom).toIntLinearMap

lemma intUnit_apply (R : Type u) [CommRing R] (k : ULift.{u} ℤ) :
    (intUnit R).hom k = (k.down : R) := rfl

/-! ### Kification -/

section Kification

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C] (M : C)

variable (X : TopCat.{u}) (A : Set X)

/-- `A` regarded as a subset of `kX` (same underlying set). -/
abbrev kSet : Set (kObj X) := A

end Kification

end StableAdams.ArithmeticFractureSquare.SingularRingPair
