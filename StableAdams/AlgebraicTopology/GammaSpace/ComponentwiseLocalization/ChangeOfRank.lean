module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Rank
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibre maps along a change of rank monoid; the localized `S⁻¹𝒰` model

Generic: for `φ : A ⟶ B` lying over an additive map `c : M →+ M'` of rank monoids
(`φ ≫ r_B = r_A ≫ Γ(c)`):

* `rk_over`, **`fibHomOver`**: the fibre maps `fib r_A X v ⟶ fib r_B X (c v)`, compatible with the
  fibre maps of based maps (`fibHomOver_fibMap`).

Instance: the grouplike-recognition model `sGamma` of `S⁻¹𝒰` with its integer rank `sRank`:

* **`sLoc L = loc sRank L`**, and on spectra **`skuLoc L = ∇(sLoc L)`**.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

section Over

variable {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] (c : M →+ M')
  {A B : GammaSpace.{0}} {rA : A ⟶ gammaSpace M} {rB : B ⟶ gammaSpace M'}

lemma rk_over (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) {X : FinPt} {K : SimplexCategoryᵒᵖ}
    (σ : (A.obj.obj X).obj K) : rk rB (((φ.hom.app X).app K).toFun σ) = vecMap c X (rk rA σ) :=
  congrArg (fun ψ => ((ψ.hom.app X).app K).toFun σ) hφ

/-- The fibre maps over `c`. -/
def fibHomOver (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) (X : FinPt) (v : Vec M X) :
    fib rA X v ⟶ fib rB X (vecMap c X v) where
  app K := ↾fun σ => ⟨((φ.hom.app X).app K).toFun σ.1, (rk_over c φ hφ σ.1).trans (by rw [σ.2])⟩
  naturality K K' θ := by
    ext σ
    exact Subtype.ext (congrArg (fun ψ => Pointed.Hom.toFun ψ σ.1) ((φ.hom.app X).naturality θ))

lemma fibHomOver_fibMap (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) {X Y : FinPt} (f : X ⟶ Y)
    (v : Vec M X) :
    fibHomOver c φ hφ X v ≫ fibMap rB f (vecMap c X v) (vecMap c Y (push f v)) (push_vecMap c f v) =
      fibMap rA f v (push f v) rfl ≫ fibHomOver c φ hφ Y (push f v) := by
  ext K σ
  exact Subtype.ext (congrArg (fun ψ => Pointed.Hom.toFun (ψ.app K) σ.1) (φ.hom.naturality f)).symm

variable (hc : ∀ m : M, c m = 0 → m = 0)

variable (L : SSet.{0} ⥤ SSet.{0})

variable {L} (η : 𝟭 SSet.{0} ⟶ L)

end Over

/-! ### The localized `S⁻¹𝒰` model -/

variable (L : SSet.{0} ⥤ SSet.{0}) {L} (η : 𝟭 SSet.{0} ⟶ L)

variable (L) in
/-- The componentwise localization of the `S⁻¹𝒰` model with its integer rank. -/
abbrev sLoc : GammaSpace.{0} := loc sRank L

variable (L) in
/-- The spectrum of the localized `S⁻¹𝒰` model. -/
abbrev skuLoc : Spectrum.{0} := (sLoc L).nabla

end StableAdams.AlgebraicPermutativeCategories.RankLocal
