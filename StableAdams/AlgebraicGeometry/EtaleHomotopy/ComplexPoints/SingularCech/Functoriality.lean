module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyLimit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the singular Čech middle object, and naturality of `α` and `β`

For a map `φ : Yo ⟶ Xo` of simplicial complex schemes and degreewise rigid-cover maps `h` over the
underlying map `fgt φ`:

* `cechDiagOver`, `cechOverMap`: the induced map of diagonal Čech simplicial schemes, over `Spec ℂ`,
  compatible with the augmentations (`cechDiagOver_aug`, `cechOverMap_aug`);
* `singOver φ A S h : singCech(A) ⟶ singCech(S)`, with **the `α` square** `singOver_comp`
  (against `retOver`) and **the `β` square** `singOver_aug` (against `Sing P(φ)`);
* uniqueness (`singOver_congr`), composition (`singOver_comp_singOver`) and the maps of the functor
  (`singCech_map_eq`);
* on the poset model: `singBetaS φ`, `setMap C φ : setC Ω C Yo ⟶ setC Ω C Xo` (restriction along
  `pullS`, as `etMap`), and the naturality squares
  `setMap_alphaC : setMap φ ≫ alphaC = alphaC ≫ etMap C (fgt φ)` and
  `setMap_betaRaw : setMap φ ≫ betaRaw = betaRaw ≫ singTargetMap φ` (`betaC = betaRaw ≫ holim(constComp)`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace SimplicialRigidCover

open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SimplicialRigidCover HoLim

variable {Ω : Type} [Field Ω] {Zo Yo Xo : SimplicialObject (Over SpecC)}

/-- The underlying map of simplicial schemes. -/
noncomputable abbrev fgt (φ : Yo ⟶ Xo) : Yo ⋙ Over.forget SpecC ⟶ Xo ⋙ Over.forget SpecC :=
  Functor.whiskerRight φ (Over.forget SpecC)

/-- Degreewise rigid-cover maps over `φ`. -/
abbrev CoverOver (φ : Yo ⟶ Xo) (A : SimplicialRigidCover Ω (Yo ⋙ Over.forget SpecC))
    (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) : Type :=
  ∀ n : SimplexCategory, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver ((fgt φ).app (op n)) (A.cover n) (S.cover n)

variable (φ : Yo ⟶ Xo) (A : SimplicialRigidCover Ω (Yo ⋙ Over.forget SpecC))
  (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) (h : CoverOver φ A S)

/-- The map of diagonal Čech simplicial schemes over `φ`. -/
noncomputable def cechDiagOver : cechDiag A ⟶ cechDiag S :=
  bisimplicialDiag.map (Functor.whiskerRight (arrowsOver (fgt φ) A S h) SimplicialObject.cechNerve)

lemma cechDiagOver_app (n : SimplexCategoryᵒᵖ) :
    (cechDiagOver φ A S h).app n = (SimplicialObject.cechNerve.map ((arrowsOver (fgt φ) A S h).app n)).app n := rfl

lemma cechDiagOver_aug : cechDiagOver φ A S h ≫ cechAug S = cechAug A ≫ fgt φ := by
  ext n : 2
  show (SimplicialObject.cechNerve.map ((arrowsOver (fgt φ) A S h).app n)).app n ≫ WidePullback.base _ =
    WidePullback.base _ ≫ (φ.app n).left
  simp only [SimplicialObject.cechNerve_map, Arrow.mapCechNerve_app]
  erw [WidePullback.lift_base]
  rfl

/-- The map of diagonal Čech simplicial schemes over `Spec ℂ`. -/
noncomputable def cechOverMap : cechOver A ⟶ cechOver S where
  app n := Over.homMk ((cechDiagOver φ A S h).app n) (by
    show (cechDiagOver φ A S h).app n ≫ (cechAug S).app n ≫ (Xo.obj n).hom = (cechAug A).app n ≫ (Yo.obj n).hom
    rw [← Category.assoc, ← NatTrans.comp_app, cechDiagOver_aug, NatTrans.comp_app, Category.assoc]
    exact congrArg ((cechAug A).app n ≫ ·) (Over.w (φ.app n)))
  naturality m n β := by
    ext
    exact (cechDiagOver φ A S h).naturality β

lemma cechOverMap_aug : cechOverMap φ A S h ≫ cechAugOver S = cechAugOver A ≫ φ := by
  ext n : 2
  exact congrArg (fun τ => NatTrans.app τ n) (cechDiagOver_aug φ A S h)

/-- **The map of singular Čech types over `φ`.** -/
noncomputable def singOver : (singCech Ω Yo).obj A ⟶ (singCech Ω Xo).obj S :=
  (singBisimp ⋙ bisimplicialDiag).map (cechOverMap φ A S h)

/-- **The `α` square**: components of singular simplices are carried by `retOver`. -/
theorem singOver_comp : singOver φ A S h ≫ singCechComp.app S = singCechComp.app A ≫ retOver (fgt φ) A S h := by
  ext k σ
  rfl

/-- **The `β` square**: the augmentations are carried by `Sing P(φ)`. -/
theorem singOver_aug :
    singOver φ A S h ≫ singCechAug.app S = singCechAug.app A ≫ (singBisimp ⋙ bisimplicialDiag).map φ :=
  (((singBisimp ⋙ bisimplicialDiag).map_comp (cechOverMap φ A S h) (cechAugOver S)).symm.trans
    (congrArg (singBisimp ⋙ bisimplicialDiag).map (cechOverMap_aug φ A S h))).trans
    ((singBisimp ⋙ bisimplicialDiag).map_comp _ _)

/-- `singOver` depends only on the base map. -/
lemma singOver_congr {φ φ' : Yo ⟶ Xo} (hφ : φ = φ') (h : CoverOver φ A S) (h' : CoverOver φ' A S) :
    singOver φ A S h = singOver φ' A S h' := by
  subst hφ
  rw [Subsingleton.elim h h']

/-- `singOver` is compatible with composition. -/
lemma singOver_comp_singOver (ψ : Zo ⟶ Yo) (B : SimplicialRigidCover Ω (Zo ⋙ Over.forget SpecC))
    (h₁ : CoverOver ψ B A) (h₂ : CoverOver φ A S) :
    singOver ψ B A h₁ ≫ singOver φ A S h₂ =
      singOver (ψ ≫ φ) B S (fun n => ((h₁ n).comp (h₂ n)).congr (by simp)) := by
  have key : Functor.whiskerRight (arrowsOver (fgt ψ) B A h₁) SimplicialObject.cechNerve ≫
      Functor.whiskerRight (arrowsOver (fgt φ) A S h₂) SimplicialObject.cechNerve =
      Functor.whiskerRight (arrowsOver (fgt (ψ ≫ φ)) B S (fun n => ((h₁ n).comp (h₂ n)).congr (by simp)))
        SimplicialObject.cechNerve := by
    rw [← Functor.whiskerRight_comp]
    congr 1
    apply NatTrans.ext
    funext m
    refine Arrow.hom_ext (T := Scheme.{0}) _ _ ?_ rfl
    change (h₁ m.unop).total ≫ (h₂ m.unop).total = (((h₁ m.unop).comp (h₂ m.unop)).congr _).total
    rw [← RigidCover.total_comp]
    exact RigidCover.total_eq_of_eq (by simp) _ _
  refine ((singBisimp ⋙ bisimplicialDiag).map_comp _ _).symm.trans (congrArg _ ?_)
  ext n : 2
  exact (congrArg (fun τ => NatTrans.app τ n) (bisimplicialDiag.map_comp _ _)).symm.trans
    (congrArg (fun τ => (bisimplicialDiag.map τ).app n) key)

/-- The maps of the singular Čech functor are `singOver (𝟙 _)`. -/
lemma singCech_map_eq {S S' : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)} (g : S ⟶ S') :
    (singCech Ω Xo).map g =
      singOver (𝟙 Xo) S S' (fun n => (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom (g.app n)).congr (by simp)) := by
  show (singBisimp ⋙ bisimplicialDiag).map (cechOverFunctor.map g) = (singBisimp ⋙ bisimplicialDiag).map _
  congr 1

/-! ### On the poset model -/

variable (C : SSet.{0} ⥤ SSet.{0}) [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))]

/-- The map `singCech ∘ φ^* ⟶ singCech` over `φ` on the poset model. -/
noncomputable def singBetaS : pullS (Ω := Ω) (fgt φ) ⋙ singRetS Ω Yo ⟶ singRetS Ω Xo where
  app a := singOver φ _ _ (betaSHom (fgt φ) a)
  naturality {a b} f := by
    show (singCech Ω Yo).map ((fromSkeleton _).map ((pullS (fgt φ)).map f)) ≫ singOver φ _ _ (betaSHom (fgt φ) b) =
      singOver φ _ _ (betaSHom (fgt φ) a) ≫ (singCech Ω Xo).map ((fromSkeleton _).map f)
    rw [singCech_map_eq, singCech_map_eq, singOver_comp_singOver, singOver_comp_singOver]
    exact singOver_congr _ _ (by simp) _ _

lemma singBetaS_app (a : PS Ω (Xo ⋙ Over.forget SpecC)) :
    (singBetaS φ).app a = singOver φ _ _ (betaSHom (fgt φ) a) := rfl

/-- **The induced map of singular Čech middle objects.** -/
noncomputable def setMap : setC Ω C Yo ⟶ setC Ω C Xo :=
  holimRestrict (pullS (fgt φ)) (singRetS Ω Yo ⋙ C) ≫ (holim _).map (Functor.whiskerRight (singBetaS φ) C)

/-- **Naturality of `α`.** -/
theorem setMap_alphaC : setMap φ C ≫ alphaC Ω C Xo = alphaC Ω C Yo ≫ StableAdams.EtaleHomotopyType.etMap C (fgt φ) := by
  rw [setMap, alphaC, alphaC, StableAdams.EtaleHomotopyType.etMap, ← Category.assoc (holim _ |>.map _), ←
    holimRestrict_naturality, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  ext a : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, ← C.map_comp]
  exact congrArg C.map (singOver_comp φ _ _ (betaSHom (fgt φ) a))

/-- The raw `β` (before the canonical identification `constComp` of `C ∘ const` with `const ∘ C`):
`betaC = betaRaw ≫ holim(constComp)` (`betaC_eq`). -/
noncomputable def betaRaw (Xo : SimplicialObject (Over SpecC)) :
    setC Ω C Xo ⟶ (holim (PS Ω (Xo ⋙ Over.forget SpecC))).obj
      ((fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Xo)) ⋙ C) :=
  (holim _).map (Functor.whiskerRight (Functor.whiskerLeft (fromSkeleton _) singCechAug) C)

omit [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))] in
lemma betaC_eq (Xo : SimplicialObject (Over SpecC)) :
    betaC Ω C Xo = betaRaw (Ω := Ω) C Xo ≫ (holim _).map (Functor.constComp _ _ C).hom := rfl

/-- The map of constant diagrams induced by `Sing P(φ)`. -/
noncomputable def singTargetNat :
    pullS (Ω := Ω) (fgt φ) ⋙ (fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Yo)) ⋙ C ⟶
      (fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Xo)) ⋙ C where
  app _ := C.map ((singBisimp ⋙ bisimplicialDiag).map φ)
  naturality _ _ _ := by simp

/-- The induced map of the targets of `β`. -/
noncomputable def singTargetMap :
    (holim (PS Ω (Yo ⋙ Over.forget SpecC))).obj
        ((fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Yo)) ⋙ C) ⟶
      (holim (PS Ω (Xo ⋙ Over.forget SpecC))).obj
        ((fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Xo)) ⋙ C) :=
  holimRestrict (pullS (fgt φ)) _ ≫ (holim _).map (singTargetNat φ C)

/-- **Naturality of `β`.** -/
theorem setMap_betaRaw : setMap φ C ≫ betaRaw (Ω := Ω) C Xo = betaRaw (Ω := Ω) C Yo ≫ singTargetMap φ C := by
  rw [setMap, betaRaw, betaRaw, singTargetMap, ← Category.assoc ((holim _).map _), ← holimRestrict_naturality,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  ext a : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, singTargetNat, ← C.map_comp]
  exact congrArg C.map (singOver_aug φ _ _ (betaSHom (fgt φ) a))

end SimplicialRigidCover

end StableAdams.AlgebraicPermutativeCategories
