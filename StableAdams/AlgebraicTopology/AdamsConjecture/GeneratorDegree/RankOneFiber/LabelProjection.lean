module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereFactorSplitting
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeNerveIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Label projections of the analytic rigid pieces and their invariance under rigid retractions

For a grading `J : Fin n → ℕ` and supports `R ⊆ S`:

* **`forgetCoord A`**: the coordinate functor `X ⋊ H ⟶ * ⋊ H` (forget the space, keep the labels);
* **`bcCmp_retr`**, `bcNerveIso_retr`: the base-change comparison is natural for rigid retractions
  (`diagBC_retr`);
* **`retr_labels`**: on generalized points of the rigid nerve, the retraction keeps the `K_J`-labels
  (`nerveFun_pts`, `retrCoord` has label map `snd`);
* `labelTop J S`, **`labelTop_retr`**: the label projection of the analytic nerve space is natural for retractions;
* `retrCT`, `singDiag_retr`, `E0an_retr_eq`, **`E0anRigIso_retr`**: `E0anRigIso` is natural for
  rigid retractions;
* **`labelSS J S`**: `E0an(D_J^S) ⟶ diag Sing B(K_J(ℂ))`, the composite of `E0anRigIso` with
  `diag Sing` of `labelTop J S` (`labelSS_eq`).
-/

open CategoryTheory CategoryTheory.Limits Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite AlgebraicGeometry
open CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

/-! ### Forgetting the space of an action -/

section Forget

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- The coordinate functor `X ⋊ H ⟶ * ⋊ H` forgetting the space and keeping the labels. -/
def forgetCoord (A : TopSimpAct X H) : TopSimpCoord A (trivTopAct H) where
  Ψ :=
    { Φ := fun _ =>
        { F := fun _ => PUnit.unit
          L := fun _ g => g
          tgt := fun _ _ => rfl
          one := fun _ => rfl
          mul := fun _ _ _ => rfl }
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := continuous_const
  contL _ := continuous_snd

theorem forgetCoord_app (A : TopSimpAct X H) (s : SimplexCategoryᵒᵖ) (p : (topDiag A).obj s) :
    ((forgetCoord A).topDiagHom.app s) p = ((PUnit.unit, p.2) : (topDiag (trivTopAct H)).obj s) := rfl

end Forget

/-! ### Rigid retractions under the base change `Spec ℂ ⟶ Spec ℤ` -/

variable {n : ℕ} (J : Fin n → ℕ)

theorem bcCmp_retr {R S : Finset (Fin n)} (h : R ⊆ S) (s : SimplexCategoryᵒᵖ) :
    (retrSimpCoord fixedSN J h).diagHom.app s ≫ bcCmp J R s =
      bcCmp J S s ≫ (Over.pullback piZ).map ((retrSimpCoord PZ J h).diagHom.app s) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hn := congrArg CommaMorphism.left (diagBC_retr (bcSN πZ) J h s)
    simp only [Over.comp_left, Over.map_map_left] at hn
    simp only [bcCmp, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst, Over.pullback_map_left,
      pullback.lift_fst_assoc, hn]
  · simp only [bcCmp, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd, Over.pullback_map_left]
    exact Over.w ((retrSimpCoord fixedSN J h).diagHom.app s)

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
/-- **Rigid retractions keep the labels**: on generalized points of the rigid nerve the retraction does not change the
`K_J`-labels. -/
theorem retr_labels {R S : Finset (Fin n)} (h : R ⊆ S) (s : SimplexCategoryᵒᵖ) {T : Over SpecC}
    (y : T ⟶ (rigN fixedSN J S).obj s) (k : Fin s.unop.len) :
    (y ≫ (retrSimpCoord fixedSN J h).diagHom.app s) ≫ snd _ _ ≫ Pi.π _ k = y ≫ snd _ _ ≫ Pi.π _ k := by
  obtain ⟨⟨x0, g⟩, rfl⟩ : ∃ p, (nervePts T).symm p = y := ⟨_, (nervePts T).symm_apply_apply y⟩
  have e := InternalCoordFunctor.nerveFun_pts (retrCoord fixedSN J s h) x0 g
  have e2 := congrArg (fun p => p.2 k) e
  have e3 := congrArg (fun p => p.2 k) ((nervePts T).apply_symm_apply (x0, g))
  refine (Category.assoc _ _ _).trans (e2.trans ?_)
  refine Eq.trans ?_ e3.symm
  change lift _ _ ≫ snd _ _ ≫ 𝟙 _ = _
  rw [Category.comp_id, lift_snd]

/-- The analytic label projection `D_J^S(ℂ)^{an} ⟶ B(K_J(ℂ))` on nerve spaces. -/
def labelTop (S : Finset (Fin n)) :
    rigN fixedSN J S ⋙ ptFunctor ⟶ topDiag (trivTopAct (Pt (fixedSN.KI J).hom)) :=
  (anRigTopIso J S).hom ≫ (forgetCoord (anAct J S)).topDiagHom

theorem ptE_ptFunctor_map {Y Y' : Over SpecC} (f : Y ⟶ Y') (x : Pt Y.hom) :
    ptE _ (ptFunctor.map f x) = ptE _ x ≫ f := rfl

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
/-- **The label projection is natural for rigid retractions.** -/
theorem labelTop_retr {R S : Finset (Fin n)} (h : R ⊆ S) :
    Functor.whiskerRight (retrSimpCoord fixedSN J h).diagHom ptFunctor ≫ labelTop J R = labelTop J S := by
  refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext rfl (funext fun k => ?_)
  have h1 := nervePtHomeo_snd J R s (ptFunctor.map ((retrSimpCoord fixedSN J h).diagHom.app s) x) k
  have h2 := nervePtHomeo_snd J S s x k
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine congrArg _ ?_
  change (ptE _ x ≫ (retrSimpCoord fixedSN J h).diagHom.app s) ≫ snd _ _ ≫ Pi.π _ k = _
  exact retr_labels J h s (ptE _ x) k

/-- The rigid retraction of the integral rigid pieces, as a map in `CT`. -/
abbrev retrCT {R S : Finset (Fin n)} (h : R ⊆ S) : rigC PZ CT hRT J S ⟶ rigC PZ CT hRT J R :=
  ObjectProperty.homMk (retrSimpCoord PZ J h).diagHom

theorem bcNerveIso_retr {R S : Finset (Fin n)} (h : R ⊆ S) :
    (retrSimpCoord fixedSN J h).diagHom ≫ (bcNerveIso J R).hom =
      (bcNerveIso J S).hom ≫ bcC.map (retrSimpCoord PZ J h).diagHom :=
  NatTrans.ext (funext fun s => bcCmp_retr J h s)

theorem E0an_map_retrCT {R S : Finset (Fin n)} (h : R ⊆ S) :
    E0an.map (retrCT J h) = (singBisimp ⋙ bisimplicialDiag).map (bcC.map (retrSimpCoord PZ J h).diagHom) := rfl

theorem E0anRigIso_hom (S : Finset (Fin n)) :
    (E0anRigIso J S).hom = (singBisimp ⋙ bisimplicialDiag).map (bcNerveIso J S).inv := rfl

/-- The base-change square of rigid retractions after `diag Sing P(·)`. -/
theorem singDiag_retr {R S : Finset (Fin n)} (h : R ⊆ S) :
    (singBisimp ⋙ bisimplicialDiag).map (bcC.map (retrSimpCoord PZ J h).diagHom) ≫
      (singBisimp ⋙ bisimplicialDiag).map (bcNerveIso J R).inv =
    (singBisimp ⋙ bisimplicialDiag).map (bcNerveIso J S).inv ≫
      (singBisimp ⋙ bisimplicialDiag).map (retrSimpCoord fixedSN J h).diagHom := by
  have e : bcC.map (retrSimpCoord PZ J h).diagHom ≫ (bcNerveIso J R).inv =
      (bcNerveIso J S).inv ≫ (retrSimpCoord fixedSN J h).diagHom :=
    (Iso.comp_inv_eq _).2 (by rw [Category.assoc, bcNerveIso_retr, Iso.inv_hom_id_assoc])
  exact ((singBisimp ⋙ bisimplicialDiag).map_comp _ _).symm.trans
    ((congrArg (singBisimp ⋙ bisimplicialDiag).map e).trans ((singBisimp ⋙ bisimplicialDiag).map_comp _ _))

theorem E0an_retr_eq {R S : Finset (Fin n)} (h : R ⊆ S) :
    E0an.map (retrCT J h) ≫ (E0anRigIso J R).hom =
    (singBisimp ⋙ bisimplicialDiag).map (bcC.map (retrSimpCoord PZ J h).diagHom) ≫
      (singBisimp ⋙ bisimplicialDiag).map (bcNerveIso J R).inv := rfl

/-- **The analytic model `E0anRigIso` is natural for rigid retractions.** -/
theorem E0anRigIso_retr {R S : Finset (Fin n)} (h : R ⊆ S) :
    E0an.map (retrCT J h) ≫ (E0anRigIso J R).hom =
      (singBisimp ⋙ bisimplicialDiag).map (bcNerveIso J S).inv ≫
        (singBisimp ⋙ bisimplicialDiag).map (retrSimpCoord fixedSN J h).diagHom :=
  (E0an_retr_eq J h).trans (singDiag_retr J h)

/-- **The label projection of the analytic rigid piece**: `E0an(D_J^S) ⟶ diag Sing B(K_J(ℂ))`. -/
def labelSS (S : Finset (Fin n)) :
    E0an.obj (rigC PZ CT hRT J S) ⟶ diagSing (topDiag (trivTopAct (Pt (fixedSN.KI J).hom))) :=
  (singBisimp ⋙ bisimplicialDiag).map (bcNerveIso J S).inv ≫ diagSingMap (labelTop J S)

theorem labelSS_eq (S : Finset (Fin n)) : labelSS J S = (E0anRigIso J S).hom ≫ diagSingMap (labelTop J S) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
