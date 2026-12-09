module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.Cospan
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edges of `X^K` from strict comparisons of cospans

For quasicategories and maps `a : E → S`, `a' : E' → S`, `b : F → S`, `φ : E → E'` with
`φ ≫ a' = a` strictly, `cospanEdge φ a a' b w` is an edge of `X^K = Map(K, Cat_∞)` from the point
`cospanD a b` to the point `cospanD a' b`: the natural transformation of cospans whose components are
`edgeOf φ`, `edgeOf (𝟙 F)`, `edgeOf (𝟙 S)`, glued from the two strictly commuting squares
`(φ, a, a', 𝟙 S)` and `(𝟙 F, b, b, 𝟙 S)` (`K × Δ[1]` is the pushout of two squares along `{2} × Δ[1]`;
a strict square of quasicategories is a map `Δ[1] × Δ[1] → nerve QCatObj → Cat_∞`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace RealizedSphereConcatenation

universe u

open SSet QCatEnr DerPB FunComplex

/-- The monotone functor of a simplex of `Δ[1]`. -/
abbrev fS {n : ℕ} (x : (Δ[1] : SSet.{u + 1}) _⦋n⦌) : Fin (n + 1) ⥤ Fin 2 :=
  (SimplexCategory.toCat.map (stdSimplex.objEquiv x)).toFunctor

variable {E E' F S : QCatObj.{u}} (φ : E ⟶ E') (a : E ⟶ S) (a' : E' ⟶ S) (b : F ⟶ S) (w : φ ≫ a' = a)

lemma cospanD_eq {E₀ : QCatObj.{u}} (a₀ : E₀ ⟶ S) :
    cospanD a₀ b = Subcomplex.homOfLE (le_of_eq Kc_eq) ≫
      horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm (edgeOf a₀).edge) (SSet.yonedaEquiv.symm (edgeOf b).edge)
        (edge_w a₀ b) := rfl

end RealizedSphereConcatenation

end StableAdams.SectionedFibrationClassification
