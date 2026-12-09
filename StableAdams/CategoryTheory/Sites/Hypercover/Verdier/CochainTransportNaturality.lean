module

public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.CochainTransport
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-!
# Maps of concrete cochain sequences

`concHMap g hg`: a map of cochain sequences `g m : A m →+ A' m` commuting with the
differentials induces `concH A d (n + 1) →+ concH A' d' (n + 1)`, through the induced map
`kerMap g hg` on cocycles.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

namespace Resolution

variable {A A' : ℕ → Type w} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (A' m)]
  {d : ∀ m, A m →+ A (m + 1)} {d' : ∀ m, A' m →+ A' (m + 1)}
  (g : ∀ m, A m →+ A' m) (hg : ∀ m x, g (m + 1) (d m x) = d' m (g m x))

/-- The map on cocycles. -/
def kerMap (m : ℕ) : (d m).ker →+ (d' m).ker where
  toFun x := ⟨g m x.1, by
    change d' m (g m x.1) = 0
    rw [← hg, x.2, map_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- **The induced map on concrete cohomology.** -/
def concHMap (n : ℕ) : concH A d (n + 1) →+ concH A' d' (n + 1) :=
  QuotientAddGroup.map _ _ (kerMap g hg (n + 1)) (by
    rintro ⟨x, hx⟩ ⟨y, rfl⟩
    exact ⟨g n y, (hg n y).symm⟩)

variable {C : Type u} [Category.{v} C] [Abelian C] {R R' : ChainComplex C ℕ} (φ : R' ⟶ R) (Y : C)
  (e : ∀ m, (R.X m ⟶ Y) ≃+ A m) (he : ∀ m ψ, e (m + 1) (R.d (m + 1) m ≫ ψ) = d m (e m ψ))
  (e' : ∀ m, (R'.X m ⟶ Y) ≃+ A' m) (he' : ∀ m ψ, e' (m + 1) (R'.d (m + 1) m ≫ ψ) = d' m (e' m ψ))
  (hφ : ∀ m ψ, e' m (φ.f m ≫ ψ) = g m (e m ψ))

end Resolution

end SheafCech

end StableAdams.EtaleHomotopyType
