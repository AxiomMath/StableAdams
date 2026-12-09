module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of block strings and the smash pair

* `restrStr`: the restriction of a block string along a map `f : Fin a → Fin n` of block indices;
* `lft`, `rgt`, `restrPair`: the two halves of `Fin (a + b)` and the restriction pair
  `∏_{a+b} → ∏_a × ∏_b` of block vectors;
* `smashProd`: the smash pair `U⁺ × W⁺ → (U × W)⁺` of one-point compactifications, which is `∞` as
  soon as one factor is (`smashProd_coe`, `smashProd_infty_left`, `smashProd_infty_right`).
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

section restr

variable {n a : ℕ} (d : Fin n → ℕ) (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n))
  (hmem : ∀ l i, l ∈ C l i) (f : Fin a → Fin n) (hf : Function.Injective f)

/-- Restricted block string. -/
abbrev restrStr (x : BStr d) : BStr (d ∘ f) := fun b => x (f b)

variable {m C f}

end restr

/-! ### The two halves of a juxtaposition and the smash pair -/

section split

variable {a b : ℕ} (D : Fin (a + b) → ℕ) (m : Fin (a + b) → ℕ)
  (C : (l : Fin (a + b)) → Fin (m l + 1) → Finset (Fin (a + b))) (hmem : ∀ l i, l ∈ C l i)

/-- The two halves of a juxtaposition. -/
abbrev lft : Fin a → Fin (a + b) := Fin.castAdd b
abbrev rgt : Fin b → Fin (a + b) := Fin.natAdd a

/-- The restriction pair `∏_{a+b} → ∏_a × ∏_b` of block vectors. -/
def restrPair (w : BVec D) : BVec (D ∘ lft) × BVec (D ∘ rgt) := (fun i => w (lft i), fun i => w (rgt i))

/-- The smash pair of two one-point compactified vectors. -/
def smashProd {U W : Type*} : OnePoint U → OnePoint W → OnePoint (U × W)
  | (u : U), (w : W) => ((u, w) : U × W)
  | _, _ => OnePoint.infty

@[simp] lemma smashProd_coe {U W : Type*} (u : U) (w : W) :
    smashProd (u : OnePoint U) (w : OnePoint W) = ((u, w) : OnePoint (U × W)) := rfl

@[simp] lemma smashProd_infty_left {U W : Type*} (q : OnePoint W) :
    smashProd (OnePoint.infty : OnePoint U) q = OnePoint.infty := by
  cases q <;> rfl

@[simp] lemma smashProd_infty_right {U W : Type*} (p : OnePoint U) :
    smashProd p (OnePoint.infty : OnePoint W) = OnePoint.infty := by
  cases p <;> rfl

end split

end StableAdams.ArithmeticFractureSquare.Coherent
