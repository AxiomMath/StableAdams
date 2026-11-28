module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SimplicialObject
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The simplices of `R_• C(x, y)` are the arrows `x → y` of `F^{n+1} C`

`HomAt C n x y` (arrows of `F^n C` whose endpoints have underlying objects `x`, `y`) is in
bijection with the hom set `F^n C(x, y)` between the canonical objects `ofX n x`, `ofX n y`
(`homAtEquiv`).
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat

lemma sigma_eqToHom {C : Type*} [Category C] {a a' b b' : C} (ha : a' = a) (hb : b = b')
    (g : a ⟶ b) : (⟨a', b', eqToHom ha ≫ g ≫ eqToHom hb⟩ : Σ c d : C, c ⟶ d) = ⟨a, b, g⟩ := by
  subst ha hb; simp

variable (X : Cat.{u, u})

/-- `HomAt C n x y ≃ F^n C(x, y)`. -/
noncomputable def homAtEquiv (n : ℕ) (x y : X) : HomAt X n x y ≃ (ofX X n x ⟶ ofX X n y) where
  toFun f := eqToHom ((congrArg (ofX X n) f.2.1).symm.trans (ofX_toX X _)) ≫ f.1.2.2 ≫
    eqToHom ((ofX_toX X _).symm.trans (congrArg (ofX X n) f.2.2))
  invFun g := ⟨⟨_, _, g⟩, toX_ofX X n x, toX_ofX X n y⟩
  left_inv f := by
    obtain ⟨⟨a, b, g⟩, ha, hb⟩ := f
    subst ha hb
    apply Subtype.ext
    exact sigma_eqToHom _ _ g
  right_inv g := by simp

end StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
