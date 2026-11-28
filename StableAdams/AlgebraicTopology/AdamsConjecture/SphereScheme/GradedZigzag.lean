module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComparisonMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.GradedD
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded comparison zigzag `S^n ⟵ E^n ⟶ D^n`, including rank zero
-/

universe v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace SimpOver

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {B : C}

/-- The identity morphism over `B`. -/
def Hom.id (K : SimpOver B) : Hom K K := ⟨𝟙 _, Category.id_comp _⟩

end SimpOver

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}

/-- A split simplicial object as a simplicial object over `B`. -/
noncomputable def toOver (K : SplitSimplicial B) : SimpOver B := ⟨K.toSimplicial, K.str⟩

/-- A morphism of split simplicial objects as a morphism over `B`. -/
noncomputable def Hom.toOver {K L : SplitSimplicial B} (φ : Hom K L) : SimpOver.Hom K.toOver L.toOver :=
  ⟨φ.toSimplicial, by ext s : 2; exact (φ.app s.unop).comm⟩

end SplitSimplicial

variable (B : Scheme.{0})

/-- The graded family `S^•` over `B`, with `S^0 = B`. -/
noncomputable def gradedS : ℕ → SimpOver B
  | 0 => SimpOver.unit B
  | n + 1 => ((sphereSplitS B).smashPow n).toOver

/-- The graded family `E^•` over `B`, with `E^0 = B`. -/
noncomputable def gradedE : ℕ → SimpOver B
  | 0 => SimpOver.unit B
  | n + 1 => ((sphereSplitD B 1).smashPow n).toOver

/-- The left leg `z^n : E^n ⟶ S^n` of the zigzag,
the identity in rank zero. -/
noncomputable def zigzagZ : (n : ℕ) → SimpOver.Hom (gradedE B n) (gradedS B n)
  | 0 => SimpOver.Hom.id _
  | n + 1 => (zPow B n).toOver

lemma zigzagZ_zero : zigzagZ B 0 = SimpOver.Hom.id _ := rfl

end StableAdams.AlgebraicPermutativeCategories
