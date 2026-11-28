module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Serre fibrations over weakly contractible bases

* **`isCubical_fiberIncl`**: if `p : E → B` is a Serre fibration and `B` is weakly contractible, every fibre inclusion
  `p⁻¹(b) → E` is a weak homotopy equivalence (homotopy sequence: `exists_fiber_joined`,
  `joined_iff_exists_liftAct`, `range_fibBoundary_eq`, `range_fiberIncl_eq`);
* `serre_restrict`: a Serre fibration restricts over any subset of the base.
-/

noncomputable section

open Set unitInterval StableAdams.ArithmeticFractureSquare.Serre CategoryTheory

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

lemma pi_unit_subsingleton (n : ℕ) (g g' : HomotopyGroup (Fin n) Unit ()) : g = g' := by
  induction g using Quotient.inductionOn with
  | h γ => induction g' using Quotient.inductionOn with
    | h δ => exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)

/-- A weakly contractible space has trivial homotopy groups. -/
lemma pi_trivial_of_wc (hB : IsCubicalWeakEquivalence (ContinuousMap.const B ())) (n : ℕ) (b : B)
    (g g' : HomotopyGroup (Fin n) B b) : g = g' :=
  (hB.2.2 n b).1 (pi_unit_subsingleton n _ _)

/-- **Fibre inclusions of a Serre fibration over a weakly contractible base are weak equivalences.** -/
theorem isCubical_fiberIncl (hp : IsSerreFibration p) (hB : IsCubicalWeakEquivalence (ContinuousMap.const B ()))
    (b : B) : IsCubicalWeakEquivalence (fiberIncl p b) := by
  have h1 : ∀ y : E, ∃ x : fiber p b, Joined (fiberIncl p b x) y := by
    intro y
    obtain ⟨x, hx⟩ := exists_fiber_joined hp (hB.2.1 (p y) b (Joined.refl _))
    exact ⟨x, hx.symm⟩
  have h2 : ∀ x x' : fiber p b, Joined (fiberIncl p b x) (fiberIncl p b x') → Joined x x' := by
    intro x x' h
    obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct hp x x x').1 h
    rw [pi_trivial_of_wc hB 1 b g 1, liftAct_one] at hg
    exact (pt0_eq_iff x x x').1 hg
  refine ⟨h1, h2, fun n x => ?_⟩
  rcases n with _ | m
  · exact bijective_map_zero_of h1 h2 x
  · constructor
    · show Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) (fiberIncl p b)
        (rfl : fiberIncl p b x = x.1))
      rw [injective_iff_map_eq_one]
      intro β hβ
      have hβ' : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b x = x.1) β = ⟦GenLoop.const⟧ :=
        hβ.trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one.symm
      have hc : (⟦GenLoop.const⟧ : HomotopyGroup (Fin (m + 1)) (fiber p b) x) ∈
          Set.range (fibBoundary hp x (m + 1)) := by
        rw [range_fibBoundary_eq hp x (m + 1)]; exact map_mk_const _ _
      have hb : β ∈ Set.range (fibBoundary hp x (m + 1)) := by
        rw [range_fibBoundary_eq hp x (m + 1)]; exact hβ'
      obtain ⟨g, hg⟩ := hb
      obtain ⟨g₀, hg₀⟩ := hc
      rw [← hg, pi_trivial_of_wc hB (m + 2) b g g₀, hg₀]
      exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one
    · intro α
      have : α ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) (fiberIncl p b)
          (rfl : fiberIncl p b x = x.1)) := by
        rw [range_fiberIncl_eq hp x (m + 1)]
        exact pi_trivial_of_wc hB (m + 1) b _ _
      exact this

/-- **A Serre fibration restricts over any subset of the base.** -/
theorem serre_restrict (hp : IsSerreFibration p) (N : Set B) :
    IsSerreFibration (⟨N.restrictPreimage p, p.continuous.restrictPreimage⟩ :
      C(p ⁻¹' N, N)) := by
  intro m g H hH
  obtain ⟨L, hL0, hpL⟩ := hp m ((⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' N, E)).comp g)
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(N, B)).comp H) (fun x => congrArg Subtype.val (hH x))
  have hmem : ∀ q, L q ∈ p ⁻¹' N := fun q => by
    show p (L q) ∈ N
    have := congrArg (fun f : C(StableAdams.ArithmeticFractureSquare.Serre.Cube m × I, B) => f q) hpL
    simp only [ContinuousMap.comp_apply] at this
    rw [this]; exact (H q).2
  refine ⟨⟨fun q => ⟨L q, hmem q⟩, L.continuous.subtype_mk _⟩, fun x => Subtype.ext (hL0 x), ?_⟩
  ext q
  have := congrArg (fun f : C(StableAdams.ArithmeticFractureSquare.Serre.Cube m × I, B) => f q) hpL
  simp only [ContinuousMap.comp_apply] at this
  exact this

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
