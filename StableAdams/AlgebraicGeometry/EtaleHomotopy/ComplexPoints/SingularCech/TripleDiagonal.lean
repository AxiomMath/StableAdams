module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.SimplexComponent
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular Čech triple diagonal of a simplicial rigid cover

Fix a simplicial complex scheme `Xo : SimplicialObject (Over SpecC)`, with underlying simplicial scheme
`Xo ⋙ Over.forget SpecC`, and an actual simplicial rigid cover `S` of it.

* `cechDiag S`: the diagonal of the bisimplicial scheme of Čech nerves of the total-cover arrows
  `U_k ⟶ X_k` (the same functor `arrowsFunctor ⋙ cechNerve ⋙ diag` as in `rigidCechType`);
  `cechAug S : cechDiag S ⟶ Xo ⋙ forget` its augmentation (`WidePullback.base`);
* `cechOver S`: the same simplicial scheme over `Spec ℂ` (structure map through the augmentation), and
  `cechOverFunctor`, functorial in maps of rigid covers;
* `singCech Ω Xo : SimplicialRigidCover Ω (Xo ⋙ forget) ⥤ SSet`, the triple diagonal: degree `k` is
  literally `Sing_k(P(widePullback X_k (k+1 copies of U_k)))` (`singCech_obj`), with the same fibre
  product scheme as `rigidCechType_obj`;
* `singCechComp : singCech ⟶ rigidCechType` (`α` before completion), from `simplexComp`;
* `singCechAug : singCech ⟶ const (diag Sing P(Xo))` (`β` before completion), from the augmentation;
* `cechPts`: the discrete point object `P(C(U))_disc`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial Topology

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace SimplicialRigidCover

variable {Ω : Type} [Field Ω] (Xo : SimplicialObject (Over SpecC))

/-- The diagonal Čech simplicial scheme of the total covers. -/
noncomputable abbrev cechDiagFunctor :
    SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC) ⥤ SimplicialObject Scheme.{0} :=
  arrowsFunctor ⋙ (Functor.whiskeringRight _ _ _).obj SimplicialObject.cechNerve ⋙ bisimplicialDiag

variable {Xo}

/-- The diagonal Čech simplicial scheme of a simplicial rigid cover. -/
noncomputable abbrev cechDiag (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) : SimplicialObject Scheme.{0} :=
  (cechDiagFunctor Xo).obj S

/-- The rigid Čech type is `π₀` of the diagonal Čech simplicial scheme. -/
lemma rigidCechType_eq_cechDiag (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) :
    (rigidCechType Ω (Xo ⋙ Over.forget SpecC)).obj S = cechDiag S ⋙ pi0 := rfl

lemma cechDiag_map (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) {m n : SimplexCategoryᵒᵖ} (β : m ⟶ n) :
    (cechDiag S).map β =
      (SimplicialObject.cechNerve.map (S.arrows.map β)).app m ≫ (S.arrows.obj n).cechNerve.map β := by
  rfl

/-- The augmentation `C_k(U) ⟶ X_k`. -/
noncomputable def cechAug (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) : cechDiag S ⟶ Xo ⋙ Over.forget SpecC where
  app n := WidePullback.base _
  naturality m n β := by
    have h1 : (S.arrows.obj n).cechNerve.map β ≫ WidePullback.base _ = WidePullback.base _ := by
      simp only [Arrow.cechNerve_map]
      erw [WidePullback.lift_base]
    have h2 : (SimplicialObject.cechNerve.map (S.arrows.map β)).app m ≫ WidePullback.base _ =
        WidePullback.base _ ≫ (S.arrows.map β).right := by
      simp only [SimplicialObject.cechNerve_map, Arrow.mapCechNerve_app]
      erw [WidePullback.lift_base]
    rw [cechDiag_map]
    erw [Category.assoc, h1, h2]
    rfl

lemma cechAug_app (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) (n : SimplexCategoryᵒᵖ) :
    (cechAug S).app n = WidePullback.base _ := rfl

lemma cechDiag_map_aug {S T : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)} (h : S ⟶ T) :
    (cechDiagFunctor Xo).map h ≫ cechAug T = cechAug S := by
  ext n : 2
  show (SimplicialObject.cechNerve.map ((arrowsMap h).app n)).app n ≫ WidePullback.base _ = WidePullback.base _
  simp only [SimplicialObject.cechNerve_map, Arrow.mapCechNerve_app]
  erw [WidePullback.lift_base]
  exact Category.comp_id (WidePullback.base _)

/-- The diagonal Čech simplicial scheme over `Spec ℂ`. -/
noncomputable def cechOver (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) : SimplicialObject (Over SpecC) where
  obj n := Over.mk ((cechAug S).app n ≫ (Xo.obj n).hom)
  map β := Over.homMk ((cechDiag S).map β) (by
    show (cechDiag S).map β ≫ (cechAug S).app _ ≫ (Xo.obj _).hom = (cechAug S).app _ ≫ (Xo.obj _).hom
    rw [← Category.assoc, (cechAug S).naturality β, Category.assoc]
    exact congrArg ((cechAug S).app _ ≫ ·) (Over.w (Xo.map β)))
  map_id n := Over.OverMorphism.ext ((cechDiag S).map_id n)
  map_comp β γ := Over.OverMorphism.ext ((cechDiag S).map_comp β γ)

/-- `cechOver` is functorial in maps of rigid covers. -/
noncomputable def cechOverFunctor : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC) ⥤ SimplicialObject (Over SpecC) where
  obj := cechOver
  map h :=
    { app := fun n => Over.homMk (((cechDiagFunctor Xo).map h).app n) (by
        show ((cechDiagFunctor Xo).map h).app n ≫ (cechAug _).app n ≫ _ = (cechAug _).app n ≫ _
        rw [← Category.assoc, ← NatTrans.comp_app, cechDiag_map_aug])
      naturality := fun m n β => Over.OverMorphism.ext (((cechDiagFunctor Xo).map h).naturality β) }
  map_id S := by
    ext n : 2
    exact congrArg (fun φ => NatTrans.app φ n) ((cechDiagFunctor Xo).map_id S)
  map_comp f g := by
    ext n : 2
    exact congrArg (fun φ => NatTrans.app φ n) ((cechDiagFunctor Xo).map_comp f g)

/-- The augmentation over `Spec ℂ`. -/
noncomputable def cechAugOver (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) : cechOver S ⟶ Xo where
  app n := Over.homMk ((cechAug S).app n)
  naturality m n β := Over.OverMorphism.ext ((cechAug S).naturality β)

lemma cechOverFunctor_map_aug {S T : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)} (h : S ⟶ T) :
    cechOverFunctor.map h ≫ cechAugOver T = cechAugOver S := by
  ext n : 2
  exact congrArg (fun φ => NatTrans.app φ n) (cechDiag_map_aug h)

variable (Ω Xo)

/-- **The singular Čech triple diagonal** `k ↦ Sing_k(P(U_k ×_{X_k} ⋯ ×_{X_k} U_k))`. -/
noncomputable def singCech : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC) ⥤ SSet.{0} :=
  cechOverFunctor ⋙ singBisimp ⋙ bisimplicialDiag

variable {Ω Xo}

/-- **Degree `k` of the singular Čech type**: the singular `k`-simplices of the analytic space of the
`(k+1)`-fold fibre product of the degree-`k` total cover over `X_k` (the scheme of `rigidCechType_obj`). -/
theorem singCech_obj (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) (k : ℕ) :
    ((singCech Ω Xo).obj S).obj (op ⦋k⦌) =
      (TopCat.toSSet.obj (TopCat.of (Pt (X := widePullback (C := Scheme.{0}) (Xo.obj (op ⦋k⦌)).left
        (fun _ : Fin (k + 1) => (S.cover ⦋k⦌).total) fun _ => (S.cover ⦋k⦌).totalMap)
          (WidePullback.base _ ≫ (Xo.obj (op ⦋k⦌)).hom)))).obj (op ⦋k⦌) :=
  rfl

/-- The underlying scheme of degree `k` of `cechOver` is the fibre product of `rigidCechType_obj`. -/
theorem cechOver_obj_left (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) (k : ℕ) :
    ((cechOver S).obj (op ⦋k⦌)).left = widePullback (C := Scheme.{0}) (Xo.obj (op ⦋k⦌)).left
      (fun _ : Fin (k + 1) => (S.cover ⦋k⦌).total) fun _ => (S.cover ⦋k⦌).totalMap := rfl

/-! ### The two maps -/

/-- **The component map `α` before completion**: a singular simplex of `C_k(U)^an` goes to the
connected component of `C_k(U)` containing it. -/
noncomputable def singCechComp : singCech Ω Xo ⟶ rigidCechType Ω (Xo ⋙ Over.forget SpecC) where
  app S :=
    { app := fun k => TypeCat.ofHom (simplexComp ((cechOver S).obj k) k)
      naturality := fun m n β => by
        ext σ
        show simplexComp ((cechOver S).obj n) n
            (((singBisimp.obj (cechOver S)).map β).app n (((singBisimp.obj (cechOver S)).obj m).map β σ)) =
          (pi0.map ((cechDiag S).map β)) (simplexComp ((cechOver S).obj m) m σ)
        exact (congrArg (fun c => (pi0.map ((cechDiag S).map β)) c)
          (simplexComp_eq _ m σ (SimplexCategory.toTop.map β.unop (Classical.arbitrary _)))).symm }
  naturality S T h := by
    ext k σ
    rfl

lemma singCechComp_app (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) (k : SimplexCategoryᵒᵖ)
    (σ : ((singCech Ω Xo).obj S).obj k) :
    ((singCechComp.app S).app k) σ = simplexComp ((cechOver S).obj k) k σ := rfl

/-- **The augmentation map `β` before completion**, to the constant diagram `diag Sing P(Xo)`. -/
noncomputable def singCechAug :
    singCech Ω Xo ⟶ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Xo) where
  app S := (singBisimp ⋙ bisimplicialDiag).map (cechAugOver S)
  naturality _S T h :=
    (((singBisimp ⋙ bisimplicialDiag).map_comp (cechOverFunctor.map h) (cechAugOver T)).symm.trans
      (congrArg (singBisimp ⋙ bisimplicialDiag).map (cechOverFunctor_map_aug h))).trans (Category.comp_id _).symm

/-! ### Points -/

variable (Ω Xo)

/-- The discrete point object `P(C(U))_disc` on rigid covers. -/
noncomputable abbrev cechPts : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC) ⥤ SSet.{0} :=
  cechOverFunctor ⋙ ptDiscFunctor

variable {Ω Xo}

end SimplicialRigidCover

end StableAdams.AlgebraicPermutativeCategories
