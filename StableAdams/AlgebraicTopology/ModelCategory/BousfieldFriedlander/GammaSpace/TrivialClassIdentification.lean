module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.TrivialClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The trivial relative classes of the reduced Γ Bousfield–Friedlander structure

`bf_gamma_trivial_relative_class_identification`: a map `f` of Γ-spaces is a BF cofibration and
weak equivalence iff every relative latching map `λ_n(f)`, `n ≥ 1`, is a trivial pointed
`Σₙ`-cofibration, and a BF fibration and weak equivalence iff every relative matching map
`μ_n(f)`, `n ≥ 1`, is an underlying trivial Kan fibration; BF cofibrations are objectwise
underlying monos and BF fibrations objectwise Kan fibrations.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PointedSimplicialSetModel.PointedModel

/-- **bf-gamma-trivial-relative-class-identification**.

`f ∈ Cof_BF ∩ W ↔ ∀ n ≥ 1, λ_n(f)` is a trivial pointed `Σₙ`-cofibration;
`f ∈ Fib_BF ∩ W ↔ ∀ n ≥ 1, μ_n(f)` is an underlying trivial Kan fibration;
BF cofibrations are objectwise underlying monos and BF fibrations objectwise Kan fibrations. -/
theorem bf_gamma_trivial_relative_class_identification :
    (∀ {A B : GammaSpace.{u}} (f : A ⟶ B), (BFCof f ∧ BFWeak f) ↔
      ∀ n : ℕ, 1 ≤ n → IsPtGCof (actOf B.obj n) (relLatch n f.hom) ∧ weP (relLatch n f.hom)) ∧
    (∀ {A B : GammaSpace.{u}} (f : A ⟶ B), (BFFib f ∧ BFWeak f) ↔
      ∀ n : ℕ, 1 ≤ n → fibP (relMatch n f.hom) ∧ weP (relMatch n f.hom)) ∧
    (∀ {A B : GammaSpace.{u}} (f : A ⟶ B), BFCof f → ∀ X : StableAdams.GammaSpaceHomotopyTheory.FinPt, cofP (f.hom.app X)) ∧
    (∀ {A B : GammaSpace.{u}} (f : A ⟶ B), BFFib f → ∀ X : StableAdams.GammaSpaceHomotopyTheory.FinPt, fibP (f.hom.app X)) :=
  ⟨fun f => trivClass_cof f, fun f => trivClass_fib f,
    fun {A B} f hf X => cofP_app_of_cof A.property B.property f.hom hf X,
    fun {A B} f hf X => fibP_app_of_fib A.property B.property f.hom hf X⟩

end StableAdams.SectionedFibrationClassification.BFGamma
