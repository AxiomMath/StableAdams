module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `ℂ`-section bijection in coordinates
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- The precomposition coordinate functor of an internal action along `f : T' ⟶ T`. -/
def preC {C : Type*} [Category C] [CartesianMonoidalCategory C] {X G : C} [GrpObj G] (A : InternalRightAct X G)
    {T T' : C} (f : T' ⟶ T) : CoordFunctor (A.pts T) (A.pts T') where
  F x := f ≫ x
  L _ g := f ≫ g
  tgt x g := by
    change f ≫ lift x g ≫ A.act = lift (f ≫ x) (f ≫ g) ≫ A.act
    rw [← Category.assoc, comp_lift]
  one _ := MonObj.comp_one f
  mul _ g h := MonObj.comp_mul f g h

/-- `Spec ℂ` over `Spec ℤ` is the base change of the unit over `Spec ℂ`. -/
def uZ : TF ℂ ≅ (Over.map πZ).obj (𝟙_ (Over SpecC)) :=
  Over.isoMk (Iso.refl _) (toZB_eq _ _)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

lemma map_OISbc_simp {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (y : 𝟙_ (Over SpecC) ⟶ fixedSN.OIS J s S) :
    ((Over.map πZ).map y ≫ OISbc (bcSN πZ) J s S) ≫ PZ.OISmap J S α =
      (Over.map πZ).map (y ≫ fixedSN.OISmap J S α) ≫ OISbc (bcSN πZ) J t S := by
  rw [Category.assoc, ← OISbc_simp, Functor.map_comp_assoc]

/-- **The coordinate functor of the `ℂ`-section bijection**: analytic points of the `ℂ`-form to `ℂ`-points of the
integral system, `x ↦ uZ ≫ (Over.map πZ) x ≫ OISbc` on objects and `g ↦ uZ ≫ (Over.map πZ) g ≫ KIbc` on labels. -/
def bcAnCoord : SimpCoord (anAct J S).D (ptsData (actSimp PZ J S) (TF ℂ)) where
  Φ s := coordComp ((anCoordE J S).Φ s)
    (coordComp (bcCoord (bcSN πZ) J S s (𝟙_ (Over SpecC))) (preC ((actSimp PZ J S).act s) (uZ.hom)))
  F_natural α o := (Category.assoc _ _ _).trans (congrArg (uZ.hom ≫ ·) (map_OISbc_simp J S α (ptE _ o)))
  L_natural _ _ _ := rfl

lemma bcCmp_fst (s : SimplexCategoryᵒᵖ) :
    (bcCmp J S s).left ≫ pullback.fst _ _ = (diagBC (bcSN πZ) J S s).left :=
  pullback.lift_fst _ _ _

/-- The `ℂ`-point corresponding to an analytic point of the `ℂ`-form. -/
lemma key_pt (s : SimplexCategoryᵒᵖ) (x : TF ℂ ⟶ (rigN PZ J S).obj s) :
    uZ.hom ≫ (Over.map πZ).map (ptE _ (((ptDiscFunctor.map (bcNerveIso J S).inv).app s) (bcPt x))) ≫
      diagBC (bcSN πZ) J S s = x := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ ((bcPt x).1 ≫ (inv (bcCmp J S s)).left) ≫ (diagBC (bcSN πZ) J S s).left = x.left
  rw [← bcCmp_fst, Category.id_comp, Category.assoc, ← Category.assoc (inv (bcCmp J S s)).left,
    ← Over.comp_left, IsIso.inv_hom_id, Over.id_left, Category.id_comp]
  exact pullback.lift_fst _ _ _

/-- **In coordinates, the `ℂ`-section bijection is the base-change coordinate functor.** -/
theorem secPt_bcAnCoord :
    secPt J S ≫ (bcAnCoord J S).ptDiagHom = (diagPtsIso (actSimp PZ J S) (TF ℂ)).hom := by
  ext s x
  let z : Pt ((rigN fixedSN J S).obj s).hom := ((ptDiscFunctor.map (bcNerveIso J S).inv).app s) (bcPt x)
  let w := nervePtHomeo J S s z
  have e1 : ((bcAnCoord J S).Φ s).op w = (preC ((actSimp PZ J S).act s) uZ.hom).op
      ((bcCoord (bcSN πZ) J S s (𝟙_ (Over SpecC))).op (((anCoordE J S).Φ s).op w)) :=
    (op_coordComp _ _ w).trans (op_coordComp _ _ _)
  have e2 : ((anCoordE J S).Φ s).op w = nervePts _ (ptE _ z) := (anRigPtsIso_eq J S s z).symm
  have e3 := (nervePts_nerveBC (bcSN πZ) J S s (ptE _ z)).symm
  have e4 := (nervePts_comp uZ.hom ((Over.map πZ).map (ptE _ z) ≫ nerveBC (bcSN πZ) J S s s.unop.len)).symm
  have e5 := congrArg (nervePts (TF ℂ)) (key_pt J S s x)
  refine e1.trans ((congrArg (fun q => (preC ((actSimp PZ J S).act s) uZ.hom).op
    ((bcCoord (bcSN πZ) J S s (𝟙_ (Over SpecC))).op q)) e2).trans ?_)
  refine (congrArg (preC ((actSimp PZ J S).act s) uZ.hom).op e3).trans ?_
  refine Eq.trans ?_ (e4.trans ?_)
  · rfl
  · exact (congrArg (nervePts (TF ℂ)) (Category.assoc _ _ _).symm).trans e5

end StableAdams.ArithmeticFractureSquare.PointNerve
