module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.LowDimensionalComponents
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher killing for algebras finite over at most one variable

**`higherKill_of_finite_le_one`**: `HigherKill p` for every `ℂ`-algebra finite over `ℂ[x₁, …, x_e]`,
`e ≤ 1` (zero algebra included, no reducedness needed), through `higherKill_specStr_line`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.ConstCoh MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- **Algebras finite over `ℂ[x₁, …, x_e]`, `e ≤ 1`.** -/
theorem higherKill_of_finite_le_one (p : ℕ) [Fact p.Prime] {e : ℕ} (he : e ≤ 1)
    (G : MvPolynomial (Fin e) ℂ →ₐ[ℂ] A) (hG : (G : MvPolynomial (Fin e) ℂ →+* A).Finite) :
    HigherKill p (Over.mk (specStr A)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
  · let r : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 0) ℂ := MvPolynomial.aeval fun _ => 0
    have hr : Function.Surjective r := fun t => by
      refine ⟨MvPolynomial.rename Fin.elim0 t, ?_⟩
      change MvPolynomial.aeval (fun _ => (0 : MvPolynomial (Fin 0) ℂ)) (MvPolynomial.rename Fin.elim0 t) = t
      rw [MvPolynomial.aeval_rename]
      conv_rhs => rw [← MvPolynomial.aeval_X_left_apply t]
      congr 2
      funext i; exact i.elim0
    exact higherKill_specStr_line p (G.comp r) (RingHom.Finite.comp hG (RingHom.Finite.of_surjective _ hr))
  · exact higherKill_specStr_line p G hG

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
