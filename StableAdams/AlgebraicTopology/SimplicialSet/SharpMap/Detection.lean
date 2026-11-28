module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SimplexCriterion
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.StdSimplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharpness detected along pullbacks

For the sharp
maps `StrictSequentialSpectrumModel.IsSharp` (Kan–Quillen weak equivalences):

* `weak_sharpMap_iff_of_isPullback`: in a pullback square `t, p', p, v`, the base change
  comparison of `p'` over `a, a'` is weak iff that of `p` over `a ≫ v, a' ≫ v` is;
* `isSharp_of_simplex_lifts`: `p : X ⟶ B` is sharp if every simplex `Δ[n] ⟶ B` factors through
  some `v : B' ⟶ B` whose pullback `p'` of `p` is sharp.

The proof uses the simplex criterion
`TwoSidedGrothendieckInvariance.SharpCore.simplicial_sharp_simplex_criterion`.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore

attribute [local instance] KanQuillen.modelCategory

/-- The base-change comparison is compatible with pasting pullbacks. -/
lemma weak_sharpMap_iff_of_isPullback {P X B' B : SSet.{u}} {t : P ⟶ X} {p' : P ⟶ B'}
    {p : X ⟶ B} {v : B' ⟶ B} (h : IsPullback t p' p v) {A A' : SSet.{u}} (a : A ⟶ B')
    (a' : A' ⟶ B') (w : A ⟶ A') (hw : w ≫ a' = a) :
    weakEquivalences SSet.{u} (sharpMap p' a a' w hw) ↔
      weakEquivalences SSet.{u} (sharpMap p (a ≫ v) (a' ≫ v) w
        (by rw [← Category.assoc, hw])) := by
  have hA : IsPullback (pullback.fst p' a ≫ t) (pullback.snd p' a) p (a ≫ v) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback p' a) h
  have hA' : IsPullback (pullback.fst p' a' ≫ t) (pullback.snd p' a') p (a' ≫ v) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback p' a') h
  refine W_of_iso_arrow hA.isoPullback hA'.isoPullback ?_
  apply pullback.hom_ext
  · simp only [sharpMap, pullback.map, Category.assoc, Category.comp_id]
    erw [IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst]
  · simp only [sharpMap, pullback.map, Category.assoc, Category.comp_id]
    erw [IsPullback.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd_assoc]

lemma weak_sharpMap_iff_of_isPullback' {P X B' B : SSet.{u}} {t : P ⟶ X} {p' : P ⟶ B'}
    {p : X ⟶ B} {v : B' ⟶ B} (h : IsPullback t p' p v) {A A' : SSet.{u}} (a : A ⟶ B')
    (a' : A' ⟶ B') (w : A ⟶ A') (hw : w ≫ a' = a) (b₀ : A ⟶ B) (b₀' : A' ⟶ B)
    (h₀ : a ≫ v = b₀) (h₀' : a' ≫ v = b₀') (hw₀ : w ≫ b₀' = b₀) :
    weakEquivalences SSet.{u} (sharpMap p' a a' w hw) ↔
      weakEquivalences SSet.{u} (sharpMap p b₀ b₀' w hw₀) := by
  subst h₀ h₀'
  exact weak_sharpMap_iff_of_isPullback h a a' w hw

/-- The simplex criterion for a map whose every simplex test is transported from a pullback
square over a lift of the simplex. -/
lemma isSharp_of_simplex_lifts {X B : SSet.{u}} (p : X ⟶ B)
    (H : ∀ ⦃n : SimplexCategory⦄ (b : SSet.stdSimplex.obj n ⟶ B),
      ∃ (P B' : SSet.{u}) (t : P ⟶ X) (p' : P ⟶ B') (v : B' ⟶ B) (c : SSet.stdSimplex.obj n ⟶ B'),
        IsPullback t p' p v ∧ IsSharp p' ∧ c ≫ v = b) :
    IsSharp p := by
  rw [simplicial_sharp_simplex_criterion]
  intro n m b α
  obtain ⟨P, B', t, p', v, c, h, hp', rfl⟩ := H b
  have h1 := hp' (SSet.stdSimplex.map α ≫ c) c (SSet.stdSimplex.map α) rfl
    (PuncturedCellRetraction.isWeakEquivalence_stdSimplex_map α)
  exact (weak_sharpMap_iff_of_isPullback' h _ _ _ rfl _ _ (Category.assoc _ _ _) rfl rfl).1 h1

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
