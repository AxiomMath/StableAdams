module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.SecondFactorization
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.UnitSquareComparison
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Q`-fibrations satisfy the old cartesian unit-square test

In the setting `PuncturedCellRetraction.QLocalData`,
assume (A4), (A5) and the pullback half of (A6)
(`StrictSequentialSpectrumModel.A6Pullback`). Every `Q`-fibration `f : X ⟶ Y` is an old fibration and its unit square
`(X, Y, QX, QY; f, η_X, η_Y, Qf)` is old homotopy cartesian. Together with the converse
`StrictSequentialSpectrumModel.q_cartesian_old_fibrations_lift` (under (A4), (A5)) this characterizes `Fib_Q` exactly.

Proof: the first-axioms theorem gives the old fibration; the second
factorization `f = (p k) i` with `i` an old cofibration and `Q`-weak gives a lift `r` with
`r i = 1`, `f r = p k`, so `f` is an arrow retract of `p k`; applying the unit-square functor
gives a retract of squares, and the unit square of `p k` is homotopy cartesian;
retract closure concludes.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

/-- The unit square of `g` is a retract of the unit square of `g'` whenever `g` is an arrow
retract of `g'` with identity on targets: retract closure of the old homotopy-cartesian
predicate, transported by the unit-square functor. -/
theorem unitSquare_cartesian_of_retract {X Y U : C} (g : X ⟶ Y) (g' : U ⟶ Y) (i : X ⟶ U)
    (r : U ⟶ X) (hig : i ≫ g' = g) (hrg : r ≫ g = g') (hir : i ≫ r = 𝟙 X)
    (h : D.IsHomotopyCartesian (D.η.app Y) (D.Q.map g') g' (D.η.app U) (unit_square D g')) :
    D.IsHomotopyCartesian (D.η.app Y) (D.Q.map g) g (D.η.app X) (unit_square D g) := by
  refine isHomotopyCartesian_of_retract D.factTrivCof (D.η.app Y) (D.Q.map g) g (D.η.app X)
    (unit_square D g) (D.η.app Y) (D.Q.map g') g' (D.η.app U) (unit_square D g')
    (𝟙 _) (D.Q.map i) (𝟙 _) i (by simp) ?_ (by simp [hig]) (D.η.naturality i).symm
    (𝟙 _) (D.Q.map r) (𝟙 _) r (by simp) ?_ (by simp [hrg]) (D.η.naturality r).symm
    (by simp) ?_ (by simp) hir h
  · rw [Category.comp_id, ← D.Q.map_comp, hig]
  · rw [Category.comp_id, ← D.Q.map_comp, hrg]
  · rw [← D.Q.map_comp, hir, D.Q.map_id]

/-- Under (A4), (A5) and the pullback half of (A6),
every `Q`-fibration is an old fibration whose unit square is old homotopy cartesian. -/
theorem q_fibrations_have_cartesian_unit (h4 : D.A4) (h5 : D.A5) (h6 : A6Pullback D)
    {X Y : C} (f : X ⟶ Y) (hf : D.FibQ f) :
    fibrations C f ∧
      D.IsHomotopyCartesian (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f) := by
  refine ⟨QLocalData.fibrations_of_fibQ D h4 hf, ?_⟩
  let fu := D.factTrivCof.factorizationData (D.Q.map f)
  let c : X ⟶ pullback (D.η.app Y) fu.p := pullback.lift f (D.η.app X ≫ fu.i) (by
    rw [Category.assoc, fu.fac]; exact unit_square D f)
  let fc := D.factCof.factorizationData c
  obtain ⟨-, -, hi, hiQ, -, -, -, -, -, -, -, hfac⟩ :=
    q_local_second_factorization_of D h4 h5 h6 f fu.i fu.p fu.hi fu.hp fu.fac c
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) fc.i fc.p fc.fac fc.hi fc.hp
  obtain ⟨-, hcart⟩ := q_resolution_unit_square_comparison_of D h4 h5 h6 f fu.i fu.p fu.hi fu.hp
    fu.fac c (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) fc.i fc.p fc.fac fc.hi fc.hp
  -- the lift `r : U ⟶ X` with `r i = 1` and `f r = p k`
  have : HasLiftingProperty fc.i f := hf fc.i ⟨hi, hiQ⟩
  have sq : CommSq (𝟙 X) fc.i f (fc.p ≫ pullback.fst _ _) := ⟨by rw [Category.id_comp, hfac]⟩
  exact unitSquare_cartesian_of_retract D f (fc.p ≫ pullback.fst _ _) fc.i sq.lift hfac
    sq.fac_right sq.fac_left hcart

/-- **The exact characterization of `Fib_Q`** under (A4), (A5) and the pullback half of (A6):
`f` is a `Q`-fibration iff it is an old fibration with old homotopy cartesian unit square. -/
theorem fibQ_iff_fibration_and_cartesian_unit (h4 : D.A4) (h5 : D.A5) (h6 : A6Pullback D)
    {X Y : C} (f : X ⟶ Y) :
    D.FibQ f ↔ fibrations C f ∧
      D.IsHomotopyCartesian (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f) :=
  ⟨q_fibrations_have_cartesian_unit D h4 h5 h6 f,
    fun ⟨hf, hc⟩ => q_cartesian_old_fibrations_lift D h4 h5 f hf hc⟩

/-- The same under the full (A6). -/
theorem fibQ_iff_fibration_and_cartesian_unit_of_A6 (h4 : D.A4) (h5 : D.A5) (h6 : D.A6)
    {X Y : C} (f : X ⟶ Y) :
    D.FibQ f ↔ fibrations C f ∧
      D.IsHomotopyCartesian (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f) :=
  fibQ_iff_fibration_and_cartesian_unit D h4 h5 (A6Pullback_of_A6 D h6) f

end StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution
