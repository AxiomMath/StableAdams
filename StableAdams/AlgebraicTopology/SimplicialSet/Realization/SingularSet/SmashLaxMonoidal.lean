module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.SmashComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherence of the pointed singular smash comparison

For based CGWH spaces (universe `0`), the pointwise smash comparison
`chi A B : Sing A ∧ Sing B ⟶ Sing (A ∧ B)` is natural, associative, symmetric and unital for the
unit `eta : S⁰ ⟶ Sing S⁰`, which sends the non-basepoint simplex to the constant simplex at
`PtCGWH.one`. Together they make `singFunctor : PtCGWH ⥤ PointedSSet` lax braided monoidal
(`singFunctor_laxMonoidal`, `singFunctor_laxBraided`).
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology
noncomputable section
namespace StableAdams.ConnectiveComplexKTheory.SingularSmash
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit StableAdams.SectionedFibrationClassification.PointedSingularSmash

/-- The constant singular simplex at the non-basepoint `one` of `S⁰`. -/
def oneSimplex (n : SimplexCategoryᵒᵖ) : (sing (𝟙_ PtCGWH.{0})).right.obj n :=
  ((TopCat.of ((𝟙_ PtCGWH.{0} : PtCGWH.{0}) : Type)).toSSetObjEquiv n).symm
    (ContinuousMap.const _ PtCGWH.one)

def etaApp (n : SimplexCategoryᵒᵖ) (s : (𝟙_ PointedSSet.{0}).right.obj n) :
    (sing (𝟙_ PtCGWH.{0})).right.obj n :=
  Option.elim (show Option PUnit.{1} from s) ((sing (𝟙_ PtCGWH.{0})).point n) (fun _ => oneSimplex n)

def etaRight : (𝟙_ PointedSSet.{0}).right ⟶ (sing (𝟙_ PtCGWH.{0})).right where
  app n := ↾(etaApp n)
  naturality n m θ := by
    ext s
    rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
    · change etaApp m ((𝟙_ PointedSSet.{0}).right.map θ ((𝟙_ PointedSSet.{0}).point n)) =
        (sing (𝟙_ PtCGWH.{0})).right.map θ (etaApp n ((𝟙_ PointedSSet.{0}).point n))
      rw [PointedSSet.map_point]
      exact (PointedSSet.map_point (sing (𝟙_ PtCGWH.{0})) θ).symm
    · apply ((TopCat.of ((𝟙_ PtCGWH.{0} : PtCGWH.{0}) : Type)).toSSetObjEquiv m).injective
      ext t
      rfl

def eta : 𝟙_ PointedSSet.{0} ⟶ sing (𝟙_ PtCGWH.{0}) :=
  Under.homMk etaRight (by
    ext n x
    change etaRight.app n ((𝟙_ PointedSSet.{0}).hom.app n x) = (sing _).hom.app n x
    rw [PointedSSet.hom_app, PointedSSet.hom_app]
    rfl)

theorem eta_point (n : SimplexCategoryᵒᵖ) :
    eta.right.app n ((𝟙_ PointedSSet.{0}).point n) = (sing (𝟙_ PtCGWH.{0})).point n := rfl

theorem eta_tensorUnitSimplex (n : SimplexCategoryᵒᵖ) :
    eta.right.app n (PointedSSet.tensorUnitSimplex n) = oneSimplex n := rfl

theorem chi_leftUnit (A : PtCGWH.{0}) :
    (eta ▷ sing A) ≫ chi (𝟙_ PtCGWH) A ≫ singMap (λ_ A).hom = (λ_ (sing A)).hom := by
  ext n s a
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
  · rw [PointedSSet.smashMk_point_left, PointedSSet.app_point, PointedSSet.app_point]
  · apply ((TopCat.of (A : Type)).toSSetObjEquivSet n).injective
    ext t
    exact rfl

theorem chi_rightUnit (A : PtCGWH.{0}) :
    (sing A ◁ eta) ≫ chi A (𝟙_ PtCGWH) ≫ singMap (ρ_ A).hom = (ρ_ (sing A)).hom := by
  ext n a s
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
  · rw [PointedSSet.smashMk_point_right, PointedSSet.app_point, PointedSSet.app_point]
  · apply ((TopCat.of (A : Type)).toSSetObjEquivSet n).injective
    ext t
    exact rfl

theorem chi_assoc (A B C : PtCGWH.{0}) :
    (chi A B ▷ sing C) ≫ chi (A ⊗ B) C ≫ singMap (α_ A B C).hom =
      (α_ (sing A) (sing B) (sing C)).hom ≫ (sing A ◁ chi B C) ≫ chi A (B ⊗ C) := by
  ext n x c
  induction x using PointedSSet.smashMk_induction with
  | h a b =>
    apply ((TopCat.of ((A ⊗ (B ⊗ C) : PtCGWH.{0}) : Type)).toSSetObjEquiv n).injective
    ext t
    exact rfl

theorem chi_braid (A B : PtCGWH.{0}) :
    chi A B ≫ singMap (β_ A B).hom = (β_ (sing A) (sing B)).hom ≫ chi B A := by
  ext n a b
  apply ((TopCat.of ((B ⊗ A : PtCGWH.{0}) : Type)).toSSetObjEquiv n).injective
  ext t
  exact rfl


theorem singMap_id (A : PtCGWH.{0}) : singMap (𝟙 A) = 𝟙 (sing A) := by
  ext n a
  rfl

theorem singMap_comp {A B C : PtCGWH.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    singMap (f ≫ g) = singMap f ≫ singMap g := by
  ext n a
  rfl

/-- The pointed singular functor `PtCGWH ⥤ PointedSSet`, with object map `sing` and
morphism map `singMap`. -/
@[simps]
def singFunctor : PtCGWH.{0} ⥤ PointedSSet.{0} where
  obj := sing
  map := singMap
  map_id := singMap_id
  map_comp := singMap_comp

theorem chi_natural_left {A B : PtCGWH.{0}} (f : A ⟶ B) (C : PtCGWH.{0}) :
    chi A C ≫ singMap (f ▷ C) = singMap f ▷ sing C ≫ chi B C := by
  ext n a c
  apply ((TopCat.of ((B ⊗ C : PtCGWH.{0}) : Type)).toSSetObjEquiv n).injective
  ext t
  exact rfl

theorem chi_natural_right (C : PtCGWH.{0}) {A B : PtCGWH.{0}} (f : A ⟶ B) :
    chi C A ≫ singMap (C ◁ f) = sing C ◁ singMap f ≫ chi C B := by
  ext n c a
  apply ((TopCat.of ((C ⊗ B : PtCGWH.{0}) : Type)).toSSetObjEquiv n).injective
  ext t
  exact rfl

instance singFunctor_laxMonoidal : singFunctor.LaxMonoidal where
  ε := eta
  μ := chi
  μ_natural_left f C := (chi_natural_left f C).symm
  μ_natural_right C f := (chi_natural_right C f).symm
  associativity := chi_assoc
  left_unitality A := (chi_leftUnit A).symm
  right_unitality A := (chi_rightUnit A).symm

instance singFunctor_laxBraided : singFunctor.LaxBraided where
  braided A B := chi_braid A B

theorem singFunctor_μ (A B : PtCGWH.{0}) : Functor.LaxMonoidal.μ singFunctor A B = chi A B := rfl
theorem singFunctor_ε : Functor.LaxMonoidal.ε singFunctor = eta := rfl

end StableAdams.ConnectiveComplexKTheory.SingularSmash
