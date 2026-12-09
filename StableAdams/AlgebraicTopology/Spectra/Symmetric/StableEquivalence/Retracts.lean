module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `W_Ω` and `W_{J_p}` are closed under retracts

* `functor_op_retract_weak`: for any `G : Cᵒᵖ ⥤ D ⥤ PointedSSet`, retracts of `f` give retracts of the
  underlying simplicial maps of `G(f)(X)`, so Kan–Quillen weakness passes to retracts (generic in `G`,
  instantiated once at `MapG`);
* `WOmega.of_retract`, `WJp.of_retract` and the `IsStableUnderRetracts` instances.
-/

open CategoryTheory Limits Opposite MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- Generic form: `X ↦ (G(-))(X)` sends retracts of `f` in `C` to retracts on underlying simplicial
sets, so it preserves retract-closure of weakness. -/
lemma functor_op_retract_weak {C : Type*} [Category C] {D : Type*} [Category D]
    (G : Cᵒᵖ ⥤ D ⥤ PointedSSet.{0}) {A B X' Y' : C} {f : A ⟶ B} {g : X' ⟶ Y'}
    (h : RetractArrow f g) (X : D)
    (hg : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((G.map g.op).app X).right) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((G.map f.op).app X).right := by
  have R : RetractArrow ((G.map f.op).app X).right ((G.map g.op).app X).right :=
    (h.op.map (G ⋙ (evaluation D PointedSSet.{0}).obj X ⋙ Under.forget _))
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.weakEquivalences).of_retract R hg

/-- **`W_Ω` is closed under retracts.** -/
theorem WOmega.of_retract {A B X Y : SymmetricSpectrum} {f : A ⟶ B} {g : X ⟶ Y}
    (h : RetractArrow f g) (hg : WOmega g) : WOmega f := fun Z hZ hZK hZΩ => by
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map f.op).app Z).right :=
    functor_op_retract_weak MapG h Z (hg.weak Z hZ hZK hZΩ)
  exact h2

/-- **`W_{J_p}` is closed under retracts.** -/
theorem WJp.of_retract {p : ℕ} {A B X Y : SymmetricSpectrum} {f : A ⟶ B} {g : X ⟶ Y}
    (h : RetractArrow f g) (hg : WJp p g) : WJp p f := fun Z hZ hZp => by
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map f.op).app Z).right :=
    functor_op_retract_weak MapG h Z (hg.weak Z hZ hZp)
  exact h2

instance WOmega.isStableUnderRetracts : WOmega.IsStableUnderRetracts where
  of_retract h hg := WOmega.of_retract h hg

instance WJp.isStableUnderRetracts (p : ℕ) : (WJp p).IsStableUnderRetracts where
  of_retract h hg := WJp.of_retract h hg

end StableAdams.ConnectiveComplexKTheory.SymStab
