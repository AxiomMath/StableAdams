module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

@[expose] public section

/-!
# The cohomology of a concrete cochain sequence

For abelian groups `A m` with differentials `d m : A m →+ A (m + 1)`, `concH A d n` is the
concrete cohomology, `ker d⁰` in degree `0` and `ker d^{n+1} / im dⁿ` above.
-/

noncomputable section

universe w v u

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

namespace Resolution

/-- **The concrete cohomology** of a cochain sequence `d m : A m →+ A (m + 1)`. -/
def concH (A : ℕ → Type w) [∀ m, AddCommGroup (A m)] (d : ∀ m, A m →+ A (m + 1)) : ℕ → Type w
  | 0 => (d 0).ker
  | n + 1 => (d (n + 1)).ker ⧸ (d n).range.addSubgroupOf (d (n + 1)).ker

instance (A : ℕ → Type w) [∀ m, AddCommGroup (A m)] (d : ∀ m, A m →+ A (m + 1)) :
    (n : ℕ) → AddCommGroup (concH A d n)
  | 0 => inferInstanceAs (AddCommGroup (d 0).ker)
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))

variable {C : Type u} [Category.{v} C] [Abelian C] (R : ChainComplex C ℕ) (Y : C)
  {A : ℕ → Type w} [∀ m, AddCommGroup (A m)] (d : ∀ m, A m →+ A (m + 1))
  (e : ∀ m, (R.X m ⟶ Y) ≃+ A m)
  (he : ∀ m (φ : R.X m ⟶ Y), e (m + 1) (R.d (m + 1) m ≫ φ) = d m (e m φ))

end Resolution

end SheafCech

end StableAdams.EtaleHomotopyType
