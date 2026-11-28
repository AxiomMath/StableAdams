module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable range of a sequential stable homotopy group

Kitchloo, proof of Theorem 5.12 ("on stabilization … an
equivalence on topological group completion"). That step needs the stage-`2k`
homotopy of the sphere levels to agree with the stable stem in the Freudenthal range.

This module proves the colimit half of that statement for any spectrum. If every suspension
homomorphism of the sequential diagram `E.stableDiagram q` is bijective from the stage `k₀` on,
then the colimit inclusion at stage `k₀` is bijective onto `E.stableHomotopyGroup q`.
`Spectrum.stableHomotopyGroup_ι_bijective` is the form used by other files.

The Freudenthal input for the sphere levels is `cubeSphereSuspension_bijective` and its
relatives; `j ≤ 2n - 2` there is the range
`i + 2 ≤ n`.
-/

open CategoryTheory Limits

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

section Sequence

/-- The forgetful functor of abelian groups preserves `ℕ`-indexed (universe-`0`) filtered colimits. -/
instance : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits _

variable {X : ℕ → AddCommGrpCat.{u}} (f : ∀ n, X n ⟶ X (n + 1))

/-- In a sequence whose transitions are bijective from `k₀` on, every transition map out of
stage `k₀` is bijective. -/
theorem ofSequence_map_bijective_of_ge (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → Function.Bijective (f k)) :
    ∀ (m : ℕ) (hm : k₀ ≤ m), Function.Bijective ((Functor.ofSequence f).map (homOfLE hm)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have e : (homOfLE (le_refl k₀) : k₀ ⟶ k₀) = 𝟙 k₀ := Subsingleton.elim _ _
    rw [e, CategoryTheory.Functor.map_id]
    exact Function.bijective_id
  | succ n hn ih =>
    have e : (homOfLE (hn.trans (Nat.le_succ n)) : k₀ ⟶ n + 1) =
        homOfLE hn ≫ homOfLE (Nat.le_add_right n 1) := Subsingleton.elim _ _
    rw [e, CategoryTheory.Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]
    change Function.Bijective (fun x => f n ((Functor.ofSequence f).map (homOfLE hn) x))
    exact (h n hn).comp ih

/-- **Stable range.** If the transitions of a sequence of abelian groups are bijective from
stage `k₀` on, the colimit inclusion at `k₀` is bijective. -/
theorem colimit_ι_ofSequence_bijective (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → Function.Bijective (f k)) :
    Function.Bijective (colimit.ι (Functor.ofSequence f) k₀) := by
  let F := Functor.ofSequence f
  have hmap := ofSequence_map_bijective_of_ge f k₀ h
  constructor
  · intro x y hxy
    obtain ⟨k, a, b, hab⟩ := Concrete.colimit_exists_of_rep_eq F x y hxy
    have hab' : a = b := Subsingleton.elim _ _
    subst hab'
    have ha : a = homOfLE (leOfHom a) := Subsingleton.elim _ _
    rw [ha] at hab
    exact (hmap k (leOfHom a)).1 hab
  · intro z
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep F z
    let m := max k₀ j
    obtain ⟨x, hx⟩ := (hmap m (le_max_left _ _)).2 (F.map (homOfLE (le_max_right k₀ j)) y)
    refine ⟨x, ?_⟩
    rw [← colimit.w F (homOfLE (le_max_left k₀ j)), ConcreteCategory.comp_apply, hx,
      ← ConcreteCategory.comp_apply, colimit.w]

end Sequence

namespace Spectrum

variable (E : Spectrum.{u})

/-- **Stable range for a spectrum.** If the suspension homomorphisms of the sequential diagram
of `π_q` are bijective from stage `k₀` on, then the stage-`k₀` homotopy group of the level
`stableN0 q + k₀` maps bijectively onto `E.stableHomotopyGroup q`. -/
theorem stableHomotopyGroup_ι_bijective (q : ℤ) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k →
      Function.Bijective (E.suspHom (stableN0 q + k) (stableS0 q + k))) :
    Function.Bijective (colimit.ι (E.stableDiagram q) k₀) :=
  colimit_ι_ofSequence_bijective _ k₀ fun k hk => h k hk

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
