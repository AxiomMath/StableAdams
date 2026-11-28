module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Γ-space bar construction and its loop unit

For a Γ-space `A`, the bar construction is the Γ-space
`(BA)(S) = diag_{q,r} A(S ∧ C_q)_r`, where `C = Δ[1]/∂Δ[1]` is the simplicial circle with
`C_q = 𝐪`. The objectwise simplicial loop object `Ωₛ B = M(C, B(-))` of a Γ-space is again a
Γ-space, and the unit candidate `η_A : A → Ωₛ BA` is the adjoint of
`C ∧ A(S) → BA(S)` induced by `S → S ∧ C_q`, `s ↦ (s, c)` for `c ∈ C_q`.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-- `q ↦ S ∧ C_q`, a simplicial finite pointed set. -/
@[simps]
def circleSmash (S : FinPt) : SimplicialObject FinPt where
  obj K := FinPt.smashObj S (circle.obj K)
  map θ := FinPt.smashHom (𝟙 S) (circle.map θ)
  map_id K := by
    rw [CategoryTheory.Functor.map_id]
    exact FinPt.smash.map_id (S, circle.obj K)
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp]
    exact FinPt.smash.map_comp (X := (S, _)) (Y := (S, _)) (Z := (S, _))
      ((𝟙 S, circle.map f) : (S, _) ⟶ (S, _)) ((𝟙 S, circle.map g) : (S, _) ⟶ (S, _))

namespace GammaSpace

variable (A : GammaSpace.{u})

lemma subsingleton_of_n_eq_zero {X : FinPt} (h : X.n = 0) (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((A.obj.obj X).obj K) := by
  obtain rfl := FinPt.eq_of_n_eq_zero h
  exact A.property K

/-- The bar construction `(BA)(S) = diag A(S ∧ C_•)_•`. -/
def barObj (S : FinPt) : PtSSet.{u} := diagonal (circleSmash S ⋙ A.obj)

/-! ### Objectwise loops -/

/-! ### The loop unit -/

end GammaSpace

end StableAdams.GammaSpaceHomotopyTheory
