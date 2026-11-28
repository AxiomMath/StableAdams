module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMap
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.CoordinateReindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The explicit formulas of the algebraic May maps
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {m n : ℕ}
  {I : Fin m → ℕ} (d : PtMap m n)

/-- The arrow of `p ≫ Φ_d` is the reindexing of the arrow of `p`. -/
theorem Φd_mayMor (p : T ⟶ P.OI I s ⊗ P.KI I) :
    ((fixedMorEquiv P s T _).symm (p ≫ Φd P s I d)).1 = MayMor.reindex d ((fixedMorEquiv P s T I).symm p).1 := by
  rw [← gammaFixedMor_symm]; rfl

/-- The singleton label at `t` of the
arrow of `p ≫ Φ_d` is `c_{A_t}⁻¹ (⊗_{u ∈ A_t} g_u) c'_{A_t}`, with `c` the coordinates of the source
and `c'` those of the target. -/
theorem Φd_label (p : T ⟶ P.OI I s ⊗ P.KI I) (t : Fin n) :
    ((fixedMorEquiv P s T _).symm (p ≫ Φd P s I d)).1.hom.α {t} =
      (P.PC s T).cmp ((P.PC s T).cmp
        ((P.PC s T).invM ((MayCoord.ofOb ((fixedMorEquiv P s T I).symm p).1.src).e (d.pre {t})))
        (fT (MayHom.toLab ((fixedMorEquiv P s T I).symm p).1.hom).1 (sl (d.pre {t}))))
        ((MayCoord.ofOb ((fixedMorEquiv P s T I).symm p).1.tgt).e (d.pre {t})) := by
  rw [Φd_mayMor]
  exact reindex_label d _ t

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
