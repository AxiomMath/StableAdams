module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.SplitCoaugmented
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Fibration

@[expose] public section

/-!
# Components of simplices of the truncated totalizations

An `r`-simplex of `Tot_s Z` is a family `z` of maps on `Δ_{≤ s}`. `znS z n h` is its component
`z_n : Δ[r] ⊗ Δ[n] ⟶ Z^n` for `n ≤ s`. The components are natural in `[n]` (`znS_naturality`) and
compatible with the simplicial operators of `Tot_s Z` (`znS_cyl_map`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Assembly

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.SplitAugmentedTot StableAdams.ArithmeticFractureSquare.BKCompleteness

variable {A : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
  {ε : (CosimplicialObject.const SSet.{u}).obj A ⟶ Z} (c : Core ε)

/-- The object `[n]` of `Δ_{≤ s}`. -/
abbrev obS (s n : ℕ) (h : n ≤ s) : (degLE s).FullSubcategory := ⟨⦋n⦌, h⟩

/-- The component `z_n : Δ[r] ⊗ Δ[n] ⟶ Z^n` of an `r`-simplex of `Tot_s Z`. -/
def znS {r : SimplexCategory} {s : ℕ} (z : (degLE s).ι ⋙ cyl.obj r ⟶ (degLE s).ι ⋙ Z)
    (n : ℕ) (h : n ≤ s) : SSet.stdSimplex.obj r ⊗ Δ[n] ⟶ Z.obj ⦋n⦌ := z.app (obS s n h)

@[reassoc]
lemma znS_naturality {r : SimplexCategory} {s : ℕ}
    (z : (degLE s).ι ⋙ cyl.obj r ⟶ (degLE s).ι ⋙ Z) {n m : ℕ} (hn : n ≤ s) (hm : m ≤ s)
    (α : ⦋n⦌ ⟶ ⦋m⦌) :
    (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map α) ≫ znS z m hm = znS z n hn ≫ Z.map α :=
  z.naturality (ObjectProperty.homMk α : obS s n hn ⟶ obS s m hm)

lemma znS_cyl_map {r r' : SimplexCategory} {s : ℕ}
    (z : (degLE s).ι ⋙ cyl.obj r ⟶ (degLE s).ι ⋙ Z) (g : r' ⟶ r) (n : ℕ) (hn : n ≤ s) :
    znS (Functor.whiskerLeft (degLE s).ι (cyl.map g) ≫ z) n hn =
      (SSet.stdSimplex.map g ▷ Δ[n]) ≫ znS z n hn := rfl

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Assembly
