module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero

@[expose] public section

/-!
# Singular weak equivalences are classical weak homotopy equivalences

`KanW a` is the homotopy-set test for a map of Kan complexes: bijective on simplicial components
and on every positive simplicial homotopy group at every vertex. For a continuous map `f`,
`KanW (Sing f)` holds exactly when `f` is a weak homotopy equivalence (`kanW_sing_iff`), by the
natural singular/path-component bijection and the singular–cubical comparison.
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

open SSet KanCx SingularCube

/-- The homotopy-set test for a map of Kan complexes. -/
def KanW {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L) : Prop :=
  Function.Bijective (SSet.mapπ₀ a) ∧
    ∀ (n : ℕ) (x : K _⦋0⦌), Function.Bijective (mapπ (n := n + 1) a (rfl : a.app _ x = a.app _ x))

lemma bijective_iff_of_conj {A B A' B' : Type*} (e₁ : A ≃ A') (e₂ : B ≃ B') {g : A → B}
    {g' : A' → B'} (h : ∀ a, e₂ (g a) = g' (e₁ a)) : Function.Bijective g ↔ Function.Bijective g' := by
  have hg : g = e₂.symm ∘ g' ∘ e₁ := by
    funext a; simp [← h]
  rw [hg]
  constructor
  · intro hb
    have := (e₂.bijective.comp hb).comp e₁.symm.bijective
    simpa [Function.comp_def] using this
  · intro hb
    exact e₂.symm.bijective.comp (hb.comp e₁.bijective)

/-- **Classical interpretation of the singular criterion.** -/
theorem kanW_sing_iff {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    KanW (TopCat.toSSet.map f) ↔ IsWeakHomotopyEquivalence f.hom := by
  have h0 : Function.Bijective (SSet.mapπ₀ (TopCat.toSSet.map f)) ↔
      Function.Bijective (zerothMap f.hom) :=
    bijective_iff_of_conj (singularPiZeroEquiv Y) (singularPiZeroEquiv Z)
      (singularPiZeroEquiv_naturality f)
  have hn : ∀ (n : ℕ) (y : Y), Function.Bijective
      (mapπ (n := n + 1) (TopCat.toSSet.map f) (y0_map (t := y) f)) ↔
        Function.Bijective (homotopyGroupMap (Fin (n + 1)) f.hom y) := fun n y =>
    bijective_iff_of_conj singularCubicalEquiv singularCubicalEquiv
      (singularCubicalEquiv_naturality f)
  constructor
  · rintro ⟨hπ₀, hπ⟩
    exact ⟨h0.1 hπ₀, fun n y => (hn n y).1 (hπ n (y0 y))⟩
  · rintro ⟨hπ₀, hπ⟩
    refine ⟨h0.2 hπ₀, fun n x => ?_⟩
    obtain ⟨y, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := Y)).symm.surjective x
    exact (hn n y).2 (hπ n y)

end StableAdams.GammaSpaceHomotopyTheory
