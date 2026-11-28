module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The first `Q`-local model axioms

In the setting `PuncturedCellRetraction.QLocalData`
(a proper model category with chosen factorizations, `Q`,
`η`), assuming only (A4):

* `fibQ_inf_wQ_eq`: `Fib_Q ∩ W_Q` is exactly the old trivial fibrations;
* two-out-of-three for `W_Q` (`wQ_hasTwoOutOfThree`, needs no hypothesis);
* retract closure of `W_Q`, of the cofibrations and of `Fib_Q` (`wQ_isStableUnderRetracts`,
  `fibQ_isStableUnderRetracts`);
* every `Q`-fibration is an old fibration (`fibrations_of_fibQ`);
* `Fib_Q` is closed under composition and all existing pullbacks, directly from its lifting
  definition (`fibQ_comp`, `fibQ_of_isPullback`; no hypothesis).

(A5), (A6) and the other `Q`-factorization are not assumed.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

namespace QLocalData

/-- Two-out-of-three for `W_Q`. -/
theorem wQ_hasTwoOutOfThree : D.WQ.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    change weakEquivalences C (D.Q.map (f ≫ g))
    rw [D.Q.map_comp]; exact (weakEquivalences C).comp_mem _ _ hf hg
  of_postcomp f g hg hfg := by
    change weakEquivalences C (D.Q.map f)
    exact (weakEquivalences C).of_postcomp (D.Q.map f) (D.Q.map g) hg
      (by have : weakEquivalences C (D.Q.map (f ≫ g)) := hfg; rwa [D.Q.map_comp] at this)
  of_precomp f g hf hfg := by
    change weakEquivalences C (D.Q.map g)
    exact (weakEquivalences C).of_precomp (D.Q.map f) (D.Q.map g) hf
      (by have : weakEquivalences C (D.Q.map (f ≫ g)) := hfg; rwa [D.Q.map_comp] at this)

/-- Retract closure of `W_Q`. -/
theorem wQ_isStableUnderRetracts : D.WQ.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} h hg := by
    change weakEquivalences C (D.Q.map f)
    exact (weakEquivalences C).of_retract (h.map D.Q) hg

/-- Retract closure of `Fib_Q` (from its lifting definition). -/
theorem fibQ_isStableUnderRetracts : D.FibQ.IsStableUnderRetracts := by
  unfold QLocalData.FibQ; infer_instance

/-- `Fib_Q` is closed under composition (from its lifting definition). -/
theorem fibQ_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : D.FibQ f) (hg : D.FibQ g) :
    D.FibQ (f ≫ g) := by
  unfold QLocalData.FibQ at *; exact MorphismProperty.comp_mem _ _ _ hf hg

/-- `Fib_Q` is closed under all existing pullbacks (from its lifting definition). -/
theorem fibQ_of_isPullback {P X Y B : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B}
    (h : IsPullback fst snd f g) (hg : D.FibQ g) : D.FibQ fst := by
  unfold QLocalData.FibQ at *
  exact MorphismProperty.of_isPullback h.flip hg

lemma trivialFibrations_eq_rlp : trivialFibrations C = (cofibrations C).rlp :=
  (rlp_eq_of_wfs (cofibrations C) (trivialFibrations C)).symm

lemma mem_trivialFibrations_iff {X Y : C} (f : X ⟶ Y) :
    trivialFibrations C f ↔ (cofibrations C).rlp f := by rw [trivialFibrations_eq_rlp]

lemma fibrations_eq_rlp : fibrations C = (trivialCofibrations C).rlp :=
  (rlp_eq_of_wfs (trivialCofibrations C) (fibrations C)).symm

/-- **`Fib_Q ∩ W_Q` = old trivial fibrations**, under (A4). -/
theorem fibQ_inf_wQ_eq (h4 : D.A4) : D.FibQ ⊓ D.WQ = trivialFibrations C := by
  ext X Y p
  constructor
  · rintro ⟨hp, hpQ⟩
    let fac := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) p
    have hrQ : D.WQ fac.p := h4 _ fac.hp.2
    have := wQ_hasTwoOutOfThree D
    have hiQ : D.WQ fac.i := D.WQ.of_postcomp fac.i fac.p hrQ (by rw [fac.fac]; exact hpQ)
    have := hp fac.i ⟨fac.hi, hiQ⟩
    have sq : CommSq (𝟙 X) fac.i p fac.p := ⟨by rw [Category.id_comp, fac.fac]⟩
    let s := sq.lift
    have R : RetractArrow p fac.p :=
      { i := Arrow.homMk fac.i (𝟙 Y) (by simp [fac.fac])
        r := Arrow.homMk s (𝟙 Y) (by simp [s])
        retract := by ext <;> simp [s] }
    have hr : (cofibrations C).rlp fac.p := (mem_trivialFibrations_iff _).1 fac.hp
    exact (mem_trivialFibrations_iff _).2 (MorphismProperty.of_retract R hr)
  · intro hp
    refine ⟨fun A B i hi => ?_, h4 _ hp.2⟩
    exact (mem_trivialFibrations_iff p).1 hp i hi.1

/-- Every `Q`-fibration is an old fibration, under (A4). -/
theorem fibrations_of_fibQ (h4 : D.A4) {X Y : C} {p : X ⟶ Y} (hp : D.FibQ p) :
    fibrations C p := by
  rw [fibrations_eq_rlp]
  intro A B i hi
  exact hp i ⟨hi.1, h4 _ hi.2⟩

end QLocalData

end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel
