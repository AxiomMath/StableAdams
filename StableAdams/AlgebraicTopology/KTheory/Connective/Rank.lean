module

public import StableAdams.AlgebraicTopology.KTheory.Connective.GeneralLinearGammaSpace
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank to `Hℤ`

* `vecMap φ`, `push_vecMap`: an additive map `φ : M →+ M'` commutes with fibrewise sums;
* **`gammaMonoidMap φ : MonoidGamma.gammaSpace M ⟶ MonoidGamma.gammaSpace M'`**, functorial (`gammaMonoidMap_id`,
  `gammaMonoidMap_comp`); in particular **`natToInt : natGammaSpace ⟶ Γ(ℤ)`** induced by `ℕ → ℤ`;
* **`HZ := (MonoidGamma.gammaSpace ℤ).nabla`** and `HN := natGammaSpace.nabla` (the spectrum of
  `natural-number-spectrum-hz`), with `natToIntSpec : HN ⟶ HZ`;
* the coherent integer rank of `KGeom`: `rankZ = rankHom ≫ natToInt`; the dimension of `BGL^top(ℂ)`:
  `dimZ = dimHom ≫ natToInt`;
* the spectrum maps **`kuToHZ := nablaMap rankZ : kuGeom ⟶ HZ`**, `bglToHZ := nablaMap dimZ`, and **the rank square**
  `nablaMap inclΓ ≫ bglToHZ = kuToHZ` (`rank_square`), from the strict Γ-level square `incl_rank`.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Additive maps of discrete Γ-spaces -/

section MonoidMap

variable {M M' M'' : Type} [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid M''] (φ : M →+ M')

/-- `Mⁿ → M'ⁿ`, componentwise. -/
def vecMap (X : FinPt) (a : Vec M X) : Vec M' X := ⟨fun s => φ (a.1 s), by simp only [a.2, map_zero]⟩

theorem push_vecMap {X Y : FinPt} (f : X ⟶ Y) (a : Vec M X) : push f (vecMap φ X a) = vecMap φ Y (push f a) := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [push, vecMap, hs]
  · rw [push_apply_ne _ _ hs]
    change _ = φ ((push f a).1 s)
    rw [push_apply_ne _ _ hs, map_sum]
    rfl

/-- **The map of discrete Γ-spaces induced by an additive map.** -/
def gammaMonoidMap : gammaSpace M ⟶ gammaSpace M' where
  hom :=
    { app X :=
        { app _ := ⟨vecMap φ X, Subtype.ext (funext fun _ => map_zero φ)⟩
          naturality _ _ _ := Pointed.Hom.ext rfl }
      naturality X Y f := NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun a => (push_vecMap φ f a).symm)) }

theorem gammaMonoidMap_apply (X : FinPt) (K : SimplexCategoryᵒᵖ) (a : Vec M X) :
    (((gammaMonoidMap φ).hom.app X).app K).toFun a = vecMap φ X a := rfl

theorem gammaMonoidMap_id : gammaMonoidMap (AddMonoidHom.id M) = 𝟙 (gammaSpace M) := by
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun a => rfl)))

theorem gammaMonoidMap_comp (ψ : M' →+ M'') :
    gammaMonoidMap φ ≫ gammaMonoidMap ψ = gammaMonoidMap (ψ.comp φ) := by
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun a => rfl)))

end MonoidMap

/-- **`Γ(ℕ) → Γ(ℤ)`**, induced by `ℕ → ℤ`. -/
def natToInt : natGammaSpace ⟶ gammaSpace ℤ := gammaMonoidMap (Nat.castAddMonoidHom ℤ)

/-- **The Eilenberg–MacLane spectrum `Hℤ`** of the discrete Γ-space `Γ(ℤ)`. -/
abbrev HZ : Spectrum.{0} := (gammaSpace ℤ).nabla

/-- The spectrum of the additive natural-number Γ-space (`natural-number-spectrum-hz`). -/
abbrev HN : Spectrum.{0} := natGammaSpace.nabla

/-- The spectrum map `HN → Hℤ`. -/
abbrev natToIntSpec : HN ⟶ HZ := GammaSpace.nablaMap natToInt

/-! ### The integer ranks and the square -/

/-- **The coherent integer rank of `KGeom`.** -/
abbrev rankZ : KGeom ⟶ gammaSpace ℤ := rankHom ≫ natToInt

/-- **The integer dimension of `BGL^top(ℂ)`.** -/
abbrev dimZ : BGLnat ⟶ gammaSpace ℤ := dimHom ≫ natToInt

/-- **The rank of `kuGeom` to `Hℤ`.** -/
abbrev kuToHZ : kuGeom ⟶ HZ := GammaSpace.nablaMap rankZ

/-- The dimension of `BGL^top(ℂ).nabla` to `Hℤ`. -/
abbrev bglToHZ : BGLnat.nabla ⟶ HZ := GammaSpace.nablaMap dimZ

/-- The unitary inclusion on spectra. -/
abbrev inclSpec : kuGeom ⟶ BGLnat.nabla := GammaSpace.nablaMap inclΓ

end StableAdams.ConnectiveComplexKTheory.KGeom
