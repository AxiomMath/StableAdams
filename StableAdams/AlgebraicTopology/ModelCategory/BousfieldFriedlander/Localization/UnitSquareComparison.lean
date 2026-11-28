module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.SecondFactorization
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unit squares of the `Q`-resolution

In the setting `PuncturedCellRetraction.QLocalData`, assume (A4), (A5) and the pullback half of (A6). For the
resolution `QX --u--> Z --v--> QY`, `T = Y ×_{QY} Z` with projections `p : T → Y`, `a : T → Z`,
the comparison `c : X → T` and its old (cofibration, trivial fibration) factorization `c = k ∘ i`,
the unit squares of `p` and
of `p ∘ k` are old homotopy cartesian.

The proof uses the common square `(T, QZ, Y, QQY)` with top `η_Z a`, right `Qv`, bottom
`(Qη_Y) η_Y`, and the two strict maps into it with corners `(1, η_Z, 1, η_{QY})` (from the
pullback square) and `(1, Qa, 1, Qη_Y)` (from the unit square of `p`); the two iterated units
`η_{QY}` and `Qη_Y` enter only through the naturality equation `η_Y ≫ η_{QY} = η_Y ≫ Qη_Y`.
Neither their equality nor preservation of pullbacks by `Q` is assumed.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

/-- **Unit squares of the `Q`-resolution**, for the actual resolution `u, v` and any old
(cofibration, trivial fibration) factorization `c = k ∘ i` of its comparison `c`. -/
theorem q_resolution_unit_square_comparison_of (h4 : D.A4) (h5 : D.A5) (h6 : A6Pullback D)
    {X Y Z : C} (f : X ⟶ Y) (u : D.Q.obj X ⟶ Z) (v : Z ⟶ D.Q.obj Y)
    (hu : trivialCofibrations C u) (hv : fibrations C v) (huv : u ≫ v = D.Q.map f)
    (c : X ⟶ pullback (D.η.app Y) v) (hc₁ : c ≫ pullback.fst _ _ = f)
    (hc₂ : c ≫ pullback.snd _ _ = D.η.app X ≫ u)
    {U : C} (i : X ⟶ U) (k : U ⟶ pullback (D.η.app Y) v) (hik : i ≫ k = c)
    (hi : cofibrations C i) (hk : trivialFibrations C k) :
    D.IsHomotopyCartesian (D.η.app Y) (D.Q.map (pullback.fst (D.η.app Y) v))
        (pullback.fst (D.η.app Y) v) (D.η.app _) (unit_square D _) ∧
      D.IsHomotopyCartesian (D.η.app Y) (D.Q.map (k ≫ pullback.fst (D.η.app Y) v))
        (k ≫ pullback.fst (D.η.app Y) v) (D.η.app U) (unit_square D _) := by
  obtain ⟨ha, -, -, -, -, -, hZ, hQY, -, -, -, -⟩ :=
    q_local_second_factorization_of D h4 h5 h6 f u v hu hv huv c hc₁ hc₂ i k hik hi hk
  have pc : pullback.fst (D.η.app Y) v ≫ D.η.app Y = pullback.snd (D.η.app Y) v ≫ v :=
    pullback.condition
  -- naturality equations
  have nη : D.η.app Y ≫ D.η.app (D.Q.obj Y) = D.η.app Y ≫ D.Q.map (D.η.app Y) :=
    D.η.naturality (D.η.app Y)
  have nv : v ≫ D.η.app (D.Q.obj Y) = D.η.app Z ≫ D.Q.map v := D.η.naturality v
  have na : pullback.snd (D.η.app Y) v ≫ D.η.app Z =
      D.η.app _ ≫ D.Q.map (pullback.snd (D.η.app Y) v) := D.η.naturality _
  have nk : k ≫ D.η.app _ = D.η.app U ≫ D.Q.map k := D.η.naturality k
  -- the pullback square is homotopy cartesian
  have : Fibration v := (fibration_iff v).2 hv
  have hS0 : D.IsHomotopyCartesian (D.η.app Y) v (pullback.fst (D.η.app Y) v)
      (pullback.snd (D.η.app Y) v) pc :=
    isHomotopyCartesian_of_isPullback D.factTrivCof (IsPullback.of_hasPullback (D.η.app Y) v)
  -- the common square
  have wS1 : pullback.fst (D.η.app Y) v ≫ (D.η.app Y ≫ D.Q.map (D.η.app Y)) =
      (pullback.snd (D.η.app Y) v ≫ D.η.app Z) ≫ D.Q.map v := by
    rw [Category.assoc, ← nv, ← nη]; simp only [← Category.assoc, pc]
  have : WeakEquivalence (D.η.app Z) := (weakEquivalence_iff _).2 hZ
  have : WeakEquivalence (D.η.app (D.Q.obj Y)) := (weakEquivalence_iff _).2 hQY
  have hS1 : D.IsHomotopyCartesian (D.η.app Y ≫ D.Q.map (D.η.app Y)) (D.Q.map v)
      (pullback.fst (D.η.app Y) v) (pullback.snd (D.η.app Y) v ≫ D.η.app Z) wS1 :=
    (isHomotopyCartesian_iff_of_weakEquivalence D.factTrivCof (D.η.app Y) v _ _ pc
      (D.η.app Y ≫ D.Q.map (D.η.app Y)) (D.Q.map v) _ _ wS1 (𝟙 _) (D.η.app Z)
      (D.η.app (D.Q.obj Y)) (𝟙 _) (by rw [Category.id_comp, nη]) nv (by simp)
      (by simp)).1 hS0
  -- the unit square of `p`
  have : WeakEquivalence (D.Q.map (pullback.snd (D.η.app Y) v)) := (weakEquivalence_iff _).2 ha
  have : WeakEquivalence (D.Q.map (D.η.app Y)) := (weakEquivalence_iff _).2 (h5 Y).1
  have hU0 : D.IsHomotopyCartesian (D.η.app Y) (D.Q.map (pullback.fst (D.η.app Y) v))
      (pullback.fst (D.η.app Y) v) (D.η.app _) (unit_square D _) :=
    (isHomotopyCartesian_iff_of_weakEquivalence D.factTrivCof (D.η.app Y) _ _ _
      (unit_square D _) (D.η.app Y ≫ D.Q.map (D.η.app Y)) (D.Q.map v) _ _ wS1 (𝟙 _)
      (D.Q.map (pullback.snd (D.η.app Y) v)) (D.Q.map (D.η.app Y)) (𝟙 _)
      (by rw [Category.id_comp])
      (by rw [← D.Q.map_comp, ← D.Q.map_comp]; exact congrArg D.Q.map pc) (by simp)
      (by rw [Category.id_comp, na])).2 hS1
  refine ⟨hU0, ?_⟩
  -- the unit square of `p ∘ k`
  have : WeakEquivalence k := (weakEquivalence_iff k).2 hk.2
  have : WeakEquivalence (D.Q.map k) := (weakEquivalence_iff _).2 (h4 k hk.2)
  exact (isHomotopyCartesian_iff_of_weakEquivalence D.factTrivCof (D.η.app Y) _ _
      (D.η.app U) (unit_square D _) (D.η.app Y) _ _ (D.η.app _) (unit_square D _) (𝟙 _)
      (D.Q.map k) (𝟙 _) k (by simp) (by rw [Category.comp_id, D.Q.map_comp]) (by simp)
      nk.symm).2 hU0

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram
