module

public import Mathlib.Analysis.CStarAlgebra.Classes
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Splitting off a coordinate and restricting subsets of `ℂᵐ × ℂ` to a base

* `splitHomeo m`: the homeomorphism `ℂᵐ⁺¹ ≃ₜ ℂᵐ × ℂ`, `z ↦ ((z₁, …, z_m), z₀)`;
* `restrictBase D O`: the part of `D ⊆ ℂᵐ × ℂ` over a subset `O ⊆ ℂᵐ`, as a subset of `O × ℂ`.
-/

noncomputable section

open MvPolynomial Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {S : Type} [CommRing S] [Algebra ℂ S] {m : ℕ} (g : MvPolynomial (Fin m) ℂ →ₐ[ℂ] S) (t : S)

/-- Splitting off the zeroth coordinate. -/
def splitHomeo (m : ℕ) : (Fin (m + 1) → ℂ) ≃ₜ (Fin m → ℂ) × ℂ where
  toFun z := (Fin.tail z, z 0)
  invFun p := (Fin.cons p.2 p.1 : Fin (m + 1) → ℂ)
  left_inv z := Fin.cons_self_tail z
  right_inv p := by rcases p with ⟨y, x⟩; simp
  continuous_toFun := (continuous_pi fun _ => _root_.continuous_apply _).prodMk (_root_.continuous_apply 0)
  continuous_invFun := Continuous.finCons continuous_snd continuous_fst

/-- The part of `D` over `O`, as a subset of `O × ℂ`. -/
def restrictBase (D : Set ((Fin m → ℂ) × ℂ)) (O : Set (Fin m → ℂ)) : Set (O × ℂ) := {p | (p.1.1, p.2) ∈ D}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
