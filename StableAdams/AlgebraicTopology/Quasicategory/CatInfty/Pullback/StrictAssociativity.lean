module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.RightIteratedTower
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compatible tuples of maps into a chain of cospans

For a chain `c : E₀ →a₀ S₀ ←b₀ E₁ ⋯` and `n : ℕ`, `Tup c n T` is the type of compatible tuples of
maps `xₖ : T → Eₖ`, `k ≤ n`: those with `xₖ ≫ aₖ = xₖ₊₁ ≫ bₖ` for every `k < n`.
-/

open CategoryTheory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification

namespace IterPB6

universe u

open SSet QCatEnr DerPB IterPB3

variable (c : Ch.{u})

/-! ### Maps from compatible tuples -/

/-- A compatible tuple of maps `T → Eₖ`, `k ≤ n`. -/
abbrev Tup (n : ℕ) (T : SSet.{u}) : Type u :=
  {x : ∀ k : Fin (n + 1), T ⟶ (c.E k).X //
    ∀ k : Fin n, x k.castSucc ≫ (c.a k : (c.E k).X ⟶ (c.S k).X) = x k.succ ≫ (c.b k : (c.E (k + 1)).X ⟶ (c.S k).X)}

end IterPB6

end StableAdams.SectionedFibrationClassification
