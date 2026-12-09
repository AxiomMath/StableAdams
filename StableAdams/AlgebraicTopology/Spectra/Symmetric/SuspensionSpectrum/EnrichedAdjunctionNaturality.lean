module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Restriction along `φ` under the composite adjunction `L K ⊗ - ⊣ R [X, -]`

* `comp_ihom_homEquiv_symm_pre` (generic): for `L ⊣ R` and a closed monoidal `C`, restriction along
  `φ : X' ⟶ X` on the mapping side of `L K ⊗ - ⊣ R [X, -]` is precomposition with `φ ▷ L K`;
  `comp_ihom_homEquiv_symm_pre'` is the same statement for adjunctions merely equal (up to the
  displayed equalities) to the composite ones, which avoids expensive unification.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed
namespace StableAdams.SectionedFibrationClassification.SymSp

section generic
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
  {D : Type u₂} [Category.{v₂} D] {L : D ⥤ C} {R : C ⥤ D}
lemma comp_ihom_homEquiv_symm_pre (adj : L ⊣ R) {X X' : C} (φ : X' ⟶ X) {K : D} {E : C}
    (g : K ⟶ R.obj ((ihom X).obj E)) :
    ((adj.comp (ihom.adjunction X')).homEquiv K E).symm (g ≫ R.map ((MonoidalClosed.pre φ).app E)) =
      φ ▷ L.obj K ≫ ((adj.comp (ihom.adjunction X)).homEquiv K E).symm g := by
  simp only [Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
  rw [Adjunction.homEquiv_naturality_right_symm]
  exact MonoidalClosed.uncurry_pre_app (f := (adj.homEquiv K _).symm g) (g := φ)

lemma comp_ihom_homEquiv_symm_pre' (adj : L ⊣ R) {X X' : C} (φ : X' ⟶ X)
    {LX LX' : D ⥤ C} {RX RX' : C ⥤ D} (a : LX ⊣ RX) (a' : LX' ⊣ RX') (θ : RX ⟶ RX')
    (hL : LX = L ⋙ tensorLeft X) (hL' : LX' = L ⋙ tensorLeft X')
    (hR : RX = ihom X ⋙ R) (hR' : RX' = ihom X' ⋙ R)
    (ha : HEq a (adj.comp (ihom.adjunction X))) (ha' : HEq a' (adj.comp (ihom.adjunction X')))
    (hθ : HEq θ (Functor.whiskerRight (MonoidalClosed.pre φ) R))
    {K : D} {E : C} (φ' : LX'.obj K ⟶ LX.obj K) (hφ : HEq φ' (φ ▷ L.obj K)) (g : K ⟶ RX.obj E) :
    (a'.homEquiv K E).symm (g ≫ θ.app E) = φ' ≫ (a.homEquiv K E).symm g := by
  subst hL hL' hR hR'
  cases eq_of_heq ha
  cases eq_of_heq ha'
  cases eq_of_heq hθ
  cases eq_of_heq hφ
  exact comp_ihom_homEquiv_symm_pre adj φ g
end generic

end StableAdams.SectionedFibrationClassification.SymSp
