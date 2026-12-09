module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences of Kan complexes are bijective on simplicial homotopy groups

A light-import version of `StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing.bijective_mapπ_of_isWeakEquivalence`,
through Milnor's unit `K ⟶ Sing |K|` and the natural singular–cubical comparison.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.WeakPi

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx

lemma mapπ_congr {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] {n : ℕ} {x : X _⦋0⦌} {y : Y _⦋0⦌}
    {f g : X ⟶ Y} (hfg : f = g) (h : f.app _ x = y) (h' : g.app _ x = y) :
    (mapπ (n := n) f h : π X n x → π Y n y) = mapπ g h' := by
  subst hfg; rfl

/-- `Sing g` is bijective on simplicial `π_n` at `y0 t` when `g` is bijective on `π_n(·, t)`. -/
lemma bijective_sing {T T' : TopCat.{u}} (g : T ⟶ T') (t : T) (n : ℕ)
    (hg : Function.Bijective (homotopyGroupMap (Fin n) g.hom t)) :
    Function.Bijective (mapπ (n := n) (TopCat.toSSet.map g) (SingularCube.y0_map g) :
      π (TopCat.toSSet.obj T) n (SingularCube.y0 t) → π _ n (SingularCube.y0 (g t))) := by
  have e : (mapπ (n := n) (TopCat.toSSet.map g) (SingularCube.y0_map g) :
      π (TopCat.toSSet.obj T) n (SingularCube.y0 t) → π _ n (SingularCube.y0 (g t))) =
      SingularCube.singularCubicalEquiv.symm ∘ homotopyGroupMap (Fin n) g.hom t ∘
        SingularCube.singularCubicalEquiv := by
    funext a
    apply SingularCube.singularCubicalEquiv.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
      SingularCube.singularCubicalEquiv_naturality]
  rw [e]
  exact SingularCube.singularCubicalEquiv.symm.bijective.comp
    (hg.comp SingularCube.singularCubicalEquiv.bijective)

/-- **Weak equivalences of Kan complexes are bijective on `π_{n+1}`.** -/
theorem bijective_mapπ_of_weak {K L : SSet.{u}} [KanComplex K] [KanComplex L] (f : K ⟶ L)
    (hf : SSetW.IsWeakEquivalence f) (x : K _⦋0⦌) (n : ℕ) :
    Function.Bijective (mapπ f rfl : π K (n + 1) x → π L (n + 1) (f.app _ x)) := by
  have hu := KanQuillen.Milnor.bijective_mapπ_unit (n + 1) L (f.app _ x)
  have hk := KanQuillen.Milnor.bijective_mapπ_unit (n + 1) K x
  -- the right square
  have hs : ∀ (q : (TopCat.toSSet.obj (SSet.toTop.obj K)) _⦋0⦌) (y : _)
      (h : (TopCat.toSSet.map (SSet.toTop.map f)).app _ q = y),
      Function.Bijective (mapπ (n := n + 1) (TopCat.toSSet.map (SSet.toTop.map f)) h :
        π _ (n + 1) q → π _ (n + 1) y) := by
    intro q y h
    subst h
    obtain ⟨t, rfl⟩ : ∃ t, q = SingularCube.y0 t := ⟨TopCat.toSSetObj₀Equiv q, by simp⟩
    exact bijective_sing (SSet.toTop.map f) t (n + 1) (hf.2 n t)
  have hb : (TopCat.toSSet.map (SSet.toTop.map f)).app _ ((sSetTopAdj.unit.app K).app _ x) =
      (sSetTopAdj.unit.app L).app _ (f.app _ x) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) x) (sSetTopAdj.unit.naturality f)).symm
  have hc : (mapπ (n := n + 1) (sSetTopAdj.unit.app L) rfl ∘
        (mapπ f rfl : π K (n + 1) x → π L (n + 1) (f.app _ x))) =
      mapπ (n := n + 1) (TopCat.toSSet.map (SSet.toTop.map f)) hb ∘
        mapπ (n := n + 1) (x := x) (sSetTopAdj.unit.app K) rfl := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, mapπ_comp, mapπ_comp]
    exact congrFun (mapπ_congr (sSetTopAdj.unit.naturality f) _ _) a
  have h2 := (hs _ _ hb).comp hk
  rw [← hc] at h2
  exact (Function.Bijective.of_comp_iff' hu _).1 h2

end StableAdams.PLocalStableAdamsConjecture.WeakPi
