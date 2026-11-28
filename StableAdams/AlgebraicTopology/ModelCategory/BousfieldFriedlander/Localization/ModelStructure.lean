module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.SecondFactorization
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.CartesianUnitSquare
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Bousfield–Friedlander `Q`-local model structure

In the setting
`PuncturedCellRetraction.QLocalData`: a left and right proper model category
`C` with chosen functorial factorizations, `Q : C ⥤ C` and `η : 𝟭 ⟶ Q`, under (A4), (A5) and
(A6).

* `QLoc D`: the same category (a type synonym), with cofibrations the old cofibrations, weak
  equivalences `W_Q` and fibrations `Fib_Q = (Cof ∩ W_Q)^{rlp}`
  (`cofibrations_eq`, `weakEquivalences_eq`, `fibrations_eq`);
* `modelCategory D h4 h5 h6 : ModelCategory (QLoc D)`, built by Mathlib's `ModelCategory.mk'`
  from the two weak factorization systems: `(Cof, Fib_Q ∩ W_Q)` is the old
  (cofibration, trivial fibration) system (`fibQ_inf_wQ_eq`), and `(Cof ∩ W_Q, Fib_Q)` uses the
  second factorization (`q_local_second_factorization`);
* `isLeftProper`, `isRightProper`: the constructed model is proper (the two halves of (A6));
* `fibQ_iff`: `f ∈ Fib_Q` iff `f` is an old fibration with old homotopy cartesian unit square.

No simplicial enrichment, completeness, multiplication on `Q`, equality of the iterated units or
preservation of limits by `Q` is used or asserted.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.QLocalModel

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel
  StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

/-- The underlying category of the `Q`-local model structure. -/
def QLoc (_D : QLocalData C) : Type u := C

instance : Category.{v} (QLoc D) := inferInstanceAs (Category.{v} C)

instance : CategoryWithCofibrations (QLoc D) := ⟨(cofibrations C : MorphismProperty C)⟩
instance : CategoryWithWeakEquivalences (QLoc D) := ⟨(D.WQ : MorphismProperty C)⟩
instance : CategoryWithFibrations (QLoc D) := ⟨(D.FibQ : MorphismProperty C)⟩

theorem cofibrations_eq :
    (cofibrations (QLoc D) : MorphismProperty C) = cofibrations C := rfl
theorem weakEquivalences_eq : (weakEquivalences (QLoc D) : MorphismProperty C) = D.WQ := rfl
theorem fibrations_eq : (fibrations (QLoc D) : MorphismProperty C) = D.FibQ := rfl

instance : HasFiniteLimits (QLoc D) := inferInstanceAs (HasFiniteLimits C)
instance : HasFiniteColimits (QLoc D) := inferInstanceAs (HasFiniteColimits C)

instance : (weakEquivalences (QLoc D)).HasTwoOutOfThreeProperty :=
  QLocalData.wQ_hasTwoOutOfThree (C := C) D

variable {D}

theorem isWFS_cof (h4 : D.A4) :
    IsWeakFactorizationSystem (cofibrations (QLoc D)) (trivialFibrations (QLoc D)) := by
  have e : (trivialFibrations (QLoc D) : MorphismProperty C) = trivialFibrations C :=
    QLocalData.fibQ_inf_wQ_eq D h4
  change IsWeakFactorizationSystem (cofibrations C) (trivialFibrations (QLoc D) :
    MorphismProperty C)
  rw [e]
  infer_instance

theorem hasFactorization_trivCof (h4 : D.A4) (h5 : D.A5) (h6 : A6Pullback D) :
    HasFactorization (trivialCofibrations (QLoc D)) (fibrations (QLoc D)) where
  nonempty_mapFactorizationData {X Y} f := by
    obtain ⟨Z, u, v, c, U, i, k, -, -, -, -, -, -, -, -, hi, hiQ, -, -, -, -, -, hF, hfac⟩ :=
      q_local_second_factorization (C := C) D h4 h5 h6 (X := X) (Y := Y) f
    exact ⟨⟨U, i, k ≫ pullback.fst (D.η.app Y) v, hfac, ⟨hi, hiQ⟩, hF⟩⟩

theorem trivCof_isStableUnderRetracts :
    (trivialCofibrations (QLoc D)).IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} h hg :=
    ⟨(cofibrations C).of_retract h hg.1,
      (QLocalData.wQ_isStableUnderRetracts (C := C) D).of_retract h hg.2⟩

theorem isWFS_trivCof (h4 : D.A4) (h5 : D.A5) (h6 : A6Pullback D) :
    IsWeakFactorizationSystem (trivialCofibrations (QLoc D)) (fibrations (QLoc D)) := by
  have := hasFactorization_trivCof h4 h5 h6
  have := trivCof_isStableUnderRetracts (D := D)
  have : (fibrations (QLoc D)).IsStableUnderRetracts :=
    QLocalData.fibQ_isStableUnderRetracts (C := C) D
  exact IsWeakFactorizationSystem.mk' _ _ fun i p hi hp => hp i hi

/-- **The `Q`-local model structure**: old cofibrations, `W_Q` and `Fib_Q`. -/
@[instance_reducible]
noncomputable def modelCategory (h4 : D.A4) (h5 : D.A5) (h6 : D.A6) : ModelCategory (QLoc D) :=
  have := isWFS_cof h4
  have := isWFS_trivCof h4 h5 (A6Pullback_of_A6 D h6)
  ModelCategory.mk' (QLoc D)

/-- **The `Q`-local model structure is left proper** (pushout half of (A6)). -/
theorem isLeftProper (h4 : D.A4) (h5 : D.A5) (h6 : D.A6) :
    @IsLeftProper (QLoc D) _ (modelCategory h4 h5 h6) :=
  @IsLeftProper.mk (QLoc D) _ (modelCategory h4 h5 h6) fun {_ _ _ _ _ _ _ _} h ht hl =>
    ⟨h6.2 h ht.1 hl.1⟩

/-- **The `Q`-local model structure is right proper** (pullback half of (A6)). -/
theorem isRightProper (h4 : D.A4) (h5 : D.A5) (h6 : D.A6) :
    @IsRightProper (QLoc D) _ (modelCategory h4 h5 h6) :=
  @IsRightProper.mk (QLoc D) _ (modelCategory h4 h5 h6) fun {_ _ _ _ _ _ _ _} h hf hg =>
    ⟨h6.1 h hf.1 hg.1⟩

/-- **The fibration characterization**: `f` is a `Q`-fibration iff it is an old fibration and
its unit square is old homotopy cartesian. -/
theorem fibQ_iff (h4 : D.A4) (h5 : D.A5) (h6 : D.A6) {X Y : C} (f : X ⟶ Y) :
    D.FibQ f ↔ fibrations C f ∧
      D.IsHomotopyCartesian (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f) :=
  fibQ_iff_fibration_and_cartesian_unit_of_A6 D h4 h5 h6 f

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.QLocalModel
