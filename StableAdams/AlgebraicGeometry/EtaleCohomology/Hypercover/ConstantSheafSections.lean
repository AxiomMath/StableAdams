module

public import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Covering sieves of the small étale site through points

`mem_of_points`: a sieve on an object `V` of the small étale site of a scheme `X` is covering as
soon as, for every point `p` of `V`, it contains an arrow whose image contains `p`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable (X : Scheme.{u}) (A : Type u) [AddCommGroup A]

variable {X A}

/-- A sieve of the small étale site containing an arrow through every point is covering. -/
lemma mem_of_points {V : X.Etale} (S : Sieve V)
    (h : ∀ p : V.left, ∃ (Y : X.Etale) (f : Y ⟶ V) (y : Y.left), S f ∧ f.left y = p) :
    S ∈ X.smallEtaleTopology V := by
  choose Y f y hf hy using h
  refine (X.smallEtaleTopology).superset_covering ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨p⟩
    exact hf p
  · ext p
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨p, y p, hy p⟩

variable (X A)

variable {X A}

end SheafCech

end StableAdams.EtaleHomotopyType
