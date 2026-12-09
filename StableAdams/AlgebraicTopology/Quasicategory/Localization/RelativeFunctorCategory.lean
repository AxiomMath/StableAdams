module

public import Mathlib.Algebra.Group.End
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant strings in the nerve of a category

`yoneda_const_vertex`: for an object `c` of a category `C`, the `n`-simplex of `N C` obtained from
the vertex `c` along `Δ[n] ⟶ Δ[0]` is the constant string `(Functor.const _).obj c`.
-/

open CategoryTheory Limits Simplicial Opposite

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction

open SSet StableAdams.SectionedFibrationClassification

section RelW

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A)
  {B : Type (max u v)} [Category.{v} B] (V : MorphismProperty B)

variable {W V} [V.IsMultiplicative]

variable (W V)

variable [W.IsMultiplicative]

/-! ### Constant strings -/

lemma yoneda_const_vertex {C : Type (max u v)} [Category.{v} C] {n : ℕ} (c : C) :
    (SSet.yonedaEquiv (RelNerve.toPt (Δ[n] : SSet.{max u v}) ≫
      (SSet.yonedaEquiv (X := nerve C)).symm (nerveEquiv.symm c)) : ComposableArrows C n) =
      (Functor.const _).obj c :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

end RelW

end StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
