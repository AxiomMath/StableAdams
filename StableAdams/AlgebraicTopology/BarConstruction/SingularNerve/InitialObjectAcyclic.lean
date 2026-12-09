module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Cylinder
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.SimplexFamilies
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Comma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two homotopy tools for singular nerves

* **`acyclic_singNerve_of_initial`**: if an internal category has an object `c₀` and a continuous choice
  `ι x : c₀ → x` with `ι x ≫ f = ι y` for every arrow `f : x → y`, its singular nerve is integrally acyclic. The
  transformation `const c₀ ⇒ id` gives a simplicial homotopy between `B_sing (const c₀)`, which factors through `Δ⁰`,
  and the identity.
* **`FunctorPath`**, **`FunctorPath.homotopy`**: a family `F_θ` (`θ ∈ [0, 1]`) of continuous internal functors,
  jointly continuous on objects and arrows, gives a simplicial homotopy `B_sing F₀ ≃ B_sing F₁`. On a simplex
  `(σ, a)` of `B_sing C ⊗ Δ[1]` it is `t ↦ F_{λ_a(t)}(σ t)`, with the affine weights `λ_a` of
  `StableAdams.SectionedFibrationClassification.SingCyl`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification MonoidalCategory unitInterval

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

/-! ### Constant functors and initial contractions -/

section Initial

variable {C : ContArrowCat.{0}}

/-- The constant functor at an object. -/
def constF (c₀ : C.Ob) : ContArrowFunctor C C where
  obMap _ := c₀
  morMap _ := C.ident c₀
  continuous_obMap := continuous_const
  continuous_morMap := continuous_const
  src_morMap _ := C.src_ident _
  tgt_morMap _ := C.tgt_ident _
  morMap_ident _ := rfl
  morMap_comp _ _ _ := (comp_ident' _ _ (C.tgt_ident _) _).symm

/-- The constant simplices at an object. -/
def constPt (c₀ : C.Ob) : (Δ[0] : SSet.{0}) ⟶ C.singNerve where
  app Δ := TypeCat.ofHom fun _ => C.singBase c₀ Δ
  naturality _ _ _ := by
    ext x
    rfl

theorem singNerveMap_constF (c₀ : C.Ob) :
    (constF c₀).singNerveMap = StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt C.singNerve ≫ constPt c₀ := by
  ext Δ x
  apply (TopCat.toSSetObjEquivSet (C.internalNerve.obj Δ) Δ).injective
  refine ContinuousMap.ext fun t => level_ext (fun _ => rfl) fun i hi => ?_
  change C.ident c₀ = ContArrowCat.arr (C.constString c₀ Δ.unop.len) _ _ _
  rfl

/-- **A continuous initial contraction makes the singular nerve acyclic.** -/
theorem acyclic_singNerve_of_initial (c₀ : C.Ob) (ι : C.Ob → C.Mor) (hι : Continuous ι)
    (hs : ∀ x, C.src (ι x) = c₀) (ht : ∀ x, C.tgt (ι x) = x)
    (hnat : ∀ f : C.Mor, ∀ h, C.comp (ι (C.src f)) f h = ι (C.tgt f)) :
    Acyclic C.singNerve := by
  let τ : ContArrowFunctor.ContNatTrans (constF c₀) (ContArrowFunctor.id C) :=
    { app := ι
      continuous_app := hι
      src_app := hs
      tgt_app := ht
      naturality := fun f => (ident_comp' _ _ (hs _) _).trans (hnat f _).symm }
  have hh := τ.singHomotopy.chainComplexMap Zc
  have e1 : SSet.chainComplexMap (constF c₀).singNerveMap Zc =
      SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt C.singNerve) Zc ≫ SSet.chainComplexMap (constPt c₀) Zc := by
    rw [singNerveMap_constF, cmap_comp]
  have e2 : SSet.chainComplexMap (ContArrowFunctor.id C).singNerveMap Zc = 𝟙 _ := by
    rw [ContArrowFunctor.singNerveMap_id]; exact CategoryTheory.Functor.map_id _ _
  have e3 : SSet.chainComplexMap (constPt c₀) Zc ≫ SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt C.singNerve) Zc =
      𝟙 _ := by
    rw [← cmap_comp, show constPt c₀ ≫ StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt C.singNerve = 𝟙 _ from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact CategoryTheory.Functor.map_id _ _
  let E : HomotopyEquiv (C.singNerve.chainComplex Zc) ((Δ[0] : SSet.{0}).chainComplex Zc) :=
    { hom := SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt C.singNerve) Zc
      inv := SSet.chainComplexMap (constPt c₀) Zc
      homotopyHomInvId := ((Homotopy.ofEq e1).symm.trans hh).trans (Homotopy.ofEq e2)
      homotopyInvHomId := Homotopy.ofEq e3 }
  exact E.quasiIso_hom

end Initial

/-! ### Paths of functors -/

/-- **A path of continuous internal functors**, jointly continuous in the parameter. -/
structure FunctorPath (C D : ContArrowCat.{0}) where
  F : I → ContArrowFunctor C D
  cont_ob : Continuous fun p : I × C.Ob => (F p.1).obMap p.2
  cont_mor : Continuous fun p : I × C.Mor => (F p.1).morMap p.2

namespace FunctorPath

open StableAdams.SectionedFibrationClassification.SingCyl

variable {C D : ContArrowCat.{0}} (P : FunctorPath C D)

theorem continuous_family {U : SimplexCategoryᵒᵖ} {θ : Tk U → I} (hθ : Continuous θ)
    (x : C(Tk U, C.Level U.unop.len)) :
    Continuous fun t => (P.F (θ t)).levelMap U.unop.len (x t) := by
  rw [ContArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · exact P.cont_ob.comp (hθ.prodMk ((ContArrowCat.continuous_obj i).comp x.continuous))
  · exact P.cont_mor.comp (hθ.prodMk ((ContArrowCat.continuous_arr_succ i.1 i.2).comp x.continuous))

/-- The value of the cylinder on `(x, a)`. -/
def cylVal {U : SimplexCategoryᵒᵖ} (x : C.singNerve.obj U) (a : (Δ[1] : SSet.{0}).obj U) : D.singNerve.obj U :=
  (TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U).symm
    ⟨fun t => (P.F (wtI (SSet.stdSimplex.objEquiv a).toOrderHom t)).levelMap U.unop.len
        ((TopCat.toSSetObjEquivSet (C.internalNerve.obj U) U x) t),
      P.continuous_family (continuous_wtI _) _⟩

theorem cylVal_apply {U : SimplexCategoryᵒᵖ} (x : C.singNerve.obj U) (a : (Δ[1] : SSet.{0}).obj U) (t : Tk U) :
    TopCat.toSSetObjEquivSet (D.internalNerve.obj U) U (P.cylVal x a) t =
      (P.F (wtI (SSet.stdSimplex.objEquiv a).toOrderHom t)).levelMap U.unop.len
        ((TopCat.toSSetObjEquivSet (C.internalNerve.obj U) U x) t) := by
  unfold cylVal
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The cylinder of a path of functors.** -/
def cyl : C.singNerve ⊗ Δ[1] ⟶ D.singNerve where
  app U := ↾fun p => P.cylVal p.1 p.2
  naturality U V θ := by
    ext ⟨x, a⟩
    apply (TopCat.toSSetObjEquivSet (D.internalNerve.obj V) V).injective
    ext t
    have e : wtI (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ a)).toOrderHom t =
        wtI (SSet.stdSimplex.objEquiv a).toOrderHom (dlm θ t) :=
      Subtype.ext (wt_map (n := U.unop.len) θ.unop.toOrderHom (SSet.stdSimplex.objEquiv a).toOrderHom t).symm
    have h1 := P.cylVal_apply (C.singNerve.map θ x) ((Δ[1] : SSet.{0}).map θ a) t
    have h2 := P.cylVal_apply x a (dlm θ t)
    rw [e] at h1
    have nat : ∀ (A : ContArrowCat.{0}) (y : A.singNerve.obj U),
        TopCat.toSSetObjEquivSet (A.internalNerve.obj V) V (A.singNerve.map θ y) t =
          A.levelMap θ.unop (TopCat.toSSetObjEquivSet (A.internalNerve.obj U) U y (dlm θ t)) :=
      fun A y => TopCat.toSSetObjEquivSet_naturality_apply θ.unop
        ((TopCat.toSSet.map (A.internalNerve.map θ)).app U y) t
    exact ((h1.trans (congrArg _ (nat C x))).trans (congrArg (D.levelMap θ.unop) h2).symm).trans
      (nat D _).symm

theorem cyl_ι₀ : SSet.ι₀ ≫ P.cyl = (P.F 0).singNerveMap := by
  ext ⟨⟨m⟩⟩ x
  apply (TopCat.toSSetObjEquivSet _ _).injective
  ext t
  have h0 : wtI (SSet.stdSimplex.objEquiv (SSet.ι₀.app _ x).2).toOrderHom t = 0 :=
    Subtype.ext ((congrArg (fun g => wt g t) (funext (SSet.ι₀_app_snd_apply x))).trans (wt_const_zero t))
  have h := P.cylVal_apply (SSet.ι₀.app _ x).1 (SSet.ι₀.app _ x).2 t
  rw [h0] at h
  exact h

theorem cyl_ι₁ : SSet.ι₁ ≫ P.cyl = (P.F 1).singNerveMap := by
  ext ⟨⟨m⟩⟩ x
  apply (TopCat.toSSetObjEquivSet _ _).injective
  ext t
  have h1 : wtI (SSet.stdSimplex.objEquiv (SSet.ι₁.app _ x).2).toOrderHom t = 1 :=
    Subtype.ext ((congrArg (fun g => wt g t) (funext (SSet.ι₁_app_snd_apply x))).trans (wt_const_one t))
  have h := P.cylVal_apply (SSet.ι₁.app _ x).1 (SSet.ι₁.app _ x).2 t
  rw [h1] at h
  exact h

/-- **The simplicial homotopy of a path of functors.** -/
def homotopy : SSet.Homotopy (P.F 0).singNerveMap (P.F 1).singNerveMap where
  h := P.cyl
  h₀ := P.cyl_ι₀
  h₁ := P.cyl_ι₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Endpoints of a path of functors agree on integral homology.** -/
theorem homologyMap_eq (q : ℕ) :
    SSet.homologyMap (P.F 0).singNerveMap Zc q = SSet.homologyMap (P.F 1).singNerveMap Zc q :=
  P.homotopy.congr_homologyMap Zc q

end FunctorPath

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
