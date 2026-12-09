module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The induction hypothesis of the dimension induction

`IHk p d` is the induction hypothesis `IH(p, d)`: `HigherKill p` holds on `Spec B` for every reduced
`ℂ`-algebra `B` with a finite map from a polynomial ring `ℂ[x₁, …, x_e]`, `e < d`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.ConstCoh MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- The induction hypothesis `IH(p, d)`. -/
def IHk (p : ℕ) [Fact p.Prime] (d : ℕ) : Prop :=
  ∀ e < d, ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsReduced B] (G : MvPolynomial (Fin e) ℂ →ₐ[ℂ] B),
    (G : MvPolynomial (Fin e) ℂ →+* B).Finite → HigherKill p (Over.mk (specStr B))

variable {p : ℕ} [Fact p.Prime]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
