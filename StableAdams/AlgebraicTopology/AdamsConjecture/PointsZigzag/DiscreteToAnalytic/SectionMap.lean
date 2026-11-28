module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.ActionNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeNerveIso
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The discrete-to-analytic section map factors through constant singular simplices
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- **Constant singular simplices** of a simplicial space: `x ∈ Y_n ↦ (Δ^n → Y_n)` constant at `x`. -/
def cs (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) : Y ⋙ forget TopCat ⟶ diagSing Y where
  app n := TypeCat.ofHom fun x => constSimplex n x
  naturality _ _ _ := rfl

lemma cs_natural {Y Y' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Y ⟶ Y') :
    Functor.whiskerRight f (forget TopCat) ≫ cs Y' = cs Y ≫ diagSingMap f := rfl

/-- Constant singular simplices of the nerve space of a continuous action, from its underlying nerve. -/
def csA {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (A : TopSimpAct X H) : ptDiag A.D ⟶ diagSing (topDiag A) :=
  cs (topDiag A)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The underlying bijection of the `ℂ`-section map: `ℂ`-points of the integral rigid nerve to the points of the
analytic nerve space `topDiag (anAct J S)`. -/
def secPt : (E0F ℂ).obj (rigC PZ CT hRT J S) ⟶ ptDiag (anAct J S).D :=
  bcNat.app (rigC PZ CT hRT J S) ≫ ptDiscFunctor.map (bcNerveIso J S).inv ≫
    Functor.whiskerRight (anRigTopIso J S).hom (forget TopCat)

/-- **The `ℂ`-section of `topRigS`, in analytic coordinates, is a bijection followed by constant simplices.** -/
theorem topNat_sec_eq :
    topNat.app (rigC PZ CT hRT J S) ≫ (E0anRigIso J S).hom ≫ diagSingMap (anRigTopIso J S).hom =
      secPt J S ≫ csA (anAct J S) := rfl

instance isIso_bcNat_rig : IsIso (bcNat.app (rigC PZ CT hRT J S)) := by
  have : ∀ s, IsIso ((bcNat.app (rigC PZ CT hRT J S)).app s) := fun s =>
    (isIso_iff_bijective _).mpr (bcNat_bijective _ s)
  exact NatIso.isIso_of_isIso_app _

/-- `secPt` as an isomorphism. -/
def secPtIso : (E0F ℂ).obj (rigC PZ CT hRT J S) ≅ ptDiag (anAct J S).D :=
  asIso (bcNat.app (rigC PZ CT hRT J S)) ≪≫ ptDiscFunctor.mapIso (bcNerveIso J S).symm ≪≫
    Functor.isoWhiskerRight (anRigTopIso J S) (forget TopCat)

lemma secPtIso_hom : (secPtIso J S).hom = secPt J S := rfl

instance isIso_secPt : IsIso (secPt J S) := (secPtIso J S).isIso_hom

end StableAdams.ArithmeticFractureSquare.PointNerve
