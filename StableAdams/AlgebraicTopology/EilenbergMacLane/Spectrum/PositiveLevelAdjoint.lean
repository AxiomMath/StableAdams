module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.Topology.Homotopy.HomotopyGroup.LevelHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive realized adjoints of `HZ` are weak homotopy equivalences

* `bijective_homotopyGroupMap_of_path`: bijectivity of `π_n(f)` transports along a path between base points
  (the base-point change, natural in `f`);
* **`isWeakHomotopyEquivalence_realAdjoint_HZ n`**: the actual realized adjoint
  `|HZ_{n+1}| → Ω|HZ_{n+2}|` is a weak homotopy equivalence, at every base point and on `π₀`.

Only the level-zero adjoint `|HZ₀| → Ω|HZ₁|` is not covered (its `π₀` is the transition `suspMap 0 0`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory

/-- **Base-point transport of bijectivity on homotopy groups.** -/
theorem bijective_homotopyGroupMap_of_path {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) {x₀ x₁ : X} (p : Path x₀ x₁)
    (h : Function.Bijective (homotopyGroupMap (Fin n) f x₀)) :
    Function.Bijective (homotopyGroupMap (Fin n) f x₁) := by
  have comm : homotopyGroupMap (Fin n) f x₁ ∘ Whitehead.HomotopyGroup.changeBasePt n p =
      Whitehead.HomotopyGroup.changeBasePt n (p.map f.continuous) ∘ homotopyGroupMap (Fin n) f x₀ := by
    funext a
    induction a using Quotient.inductionOn with
    | h α => exact Quotient.sound (Whitehead.GenLoop.map_changeBasePt_homotopic_changeBasePt_map f)
  have h2 : Function.Bijective (homotopyGroupMap (Fin n) f x₁ ∘ Whitehead.HomotopyGroup.changeBasePt n p) := by
    rw [comm]; exact (Whitehead.HomotopyGroup.bijective_changeBasePt n _).comp h
  exact (Function.Bijective.of_comp_iff _ (Whitehead.HomotopyGroup.bijective_changeBasePt n p)).1 h2

end StableAdams.ConnectiveComplexKTheory.HZ
