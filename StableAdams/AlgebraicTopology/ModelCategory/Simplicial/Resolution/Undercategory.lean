module

public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.IndexEvaluation
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.SpecialResolution
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.BrownInvariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.UndercategoryUniverseZero
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.NatTransHomotopy
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contractible undercategories of the special resolution functors, any universes

Let `M : Type u` be a model category with
`Category.{v}` (`HammockTwoSidedGrothendieck.SpecialComma` is restricted to `Category.{0}`), with the hypotheses of
`HammockTwoSidedGrothendieck.SpecialComma` otherwise unchanged (`ModelCategory M`, `HasColimitsOfSize.{0, 0} M`,
`HasLimitsOfSize.{0, 0} M`, `SimplicialCategory M`, functorial factorizations `ffd₁`, `ffd₂`).
For the chosen special resolutions, `xᵒᵖ : Δᵒᵖ ⥤ S_Xᵒᵖ` and `y : Δᵒᵖ ⥤ T_Y` have weakly
contractible undercategories at every object, and so does `u = xᵒᵖ × y`
(`special_resolution_comma_contractibility`). The proof is that of `HammockTwoSidedGrothendieck.SpecialComma`, with
the universe-general evaluation `SkeletalCoendPresentation.IndexBarU.ev_weak` (on `SSet.{v}`), the iso
`elToB : N(G.Elements) ≅ 𝖻(Δᵒᵖ, G)` and the universe-general nerve lemmas of
`SkeletalCoendPresentation.Generic`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  MonoidalCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SpecialCommaU

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA (WContr toPt wcontr_of_weak)
open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.IndexBarU
open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Generic (wcontr_of_equivalence wcontr_nerve_prod)
open StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SpecialComma (elementsEquiv')

/-! ### Generic: comma categories as categories of elements -/

/-- The nerve of the category of elements of a set-valued `G` on `Δᵒᵖ` maps to the discrete
simplex-index bar `B G`: a chain of elements goes to its underlying chain and initial element. -/
def elToB (G : SimplexCategoryᵒᵖ ⥤ Type v) : nerve G.Elements ⟶ B G where
  app _ := TypeCat.ofHom fun c => ⟨c ⋙ Functor.Elements.π G, (c.obj 0).2⟩
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change (⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Functor.Elements.π G,
        (c.obj (θ.unop.toOrderHom 0)).2⟩ :
          Σ τ : ComposableArrows SimplexCategoryᵒᵖ n'.unop.len, G.obj (τ.obj 0)) =
      ⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Functor.Elements.π G,
        G.map (c.map (homOfLE (Fin.zero_le _))).1 (c.obj 0).2⟩
    exact Sigma.ext rfl (heq_of_eq (c.map (homOfLE (Fin.zero_le _))).2.symm)

/-- The inverse chain of elements. -/
def barToElChainU (G : SimplexCategoryᵒᵖ ⥤ Type v) {n : ℕ}
    (τ : ComposableArrows SimplexCategoryᵒᵖ n) (x : G.obj (τ.obj 0)) :
    ComposableArrows G.Elements n where
  obj k := G.elementsMk (τ.obj k) (G.map (τ.map (homOfLE (Fin.zero_le k))) x)
  map {k l} h := ⟨τ.map h, by
    change G.map (τ.map h) (G.map (τ.map (homOfLE (Fin.zero_le k))) x) =
      G.map (τ.map (homOfLE (Fin.zero_le l))) x
    rw [← Functor.map_comp_apply, ← τ.map_comp]
    rfl⟩
  map_id k := Functor.Elements.hom_ext (τ.map_id k)
  map_comp f g := Functor.Elements.hom_ext (τ.map_comp f g)

instance isIso_elToB (G : SimplexCategoryᵒᵖ ⥤ Type v) : IsIso (elToB G) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (elToB G) fun n => ?_
  rw [isIso_iff_bijective]
  refine Function.bijective_iff_has_inverse.2
    ⟨fun x => barToElChainU G x.1 x.2, fun c => ?_, fun x => ?_⟩
  · refine SignedWordHammockDiagram.ThmA.functor_ext_of_faithful (Functor.Elements.π G) (fun k => ?_) rfl
    exact congrArg (G.elementsMk _) (c.map (homOfLE (Fin.zero_le k))).2
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change G.map (x.1.map (homOfLE (Fin.zero_le 0))) x.2 = x.2
    rw [show homOfLE (Fin.zero_le (0 : Fin (n.unop.len + 1))) = 𝟙 _ from Subsingleton.elim _ _,
      x.1.map_id]
    rw [CategoryTheory.Functor.map_id]; rfl

/-- **If the simplicial set `n ↦ Hom(d, Φ[n])` is weakly contractible, so is `d ↓ Φ`.** -/
theorem wcontr_sa {Q : Type u} [Category.{v} Q] (Φ : SimplexCategoryᵒᵖ ⥤ Q) (d : Q)
    (h : WContr (show SSet.{v} from Φ ⋙ coyoneda.obj (op d))) :
    WContr (nerve (StructuredArrow d Φ)) := by
  have h1 : WContr (B (show SSet.{v} from Φ ⋙ coyoneda.obj (op d))) :=
    wcontr_of_weak _ (ev_weak _) h
  have h2 : WContr (nerve (Φ ⋙ coyoneda.obj (op d)).Elements) :=
    wcontr_of_weak (elToB _) (SSetW.isWeakEquivalence_of_isIso _) h1
  exact wcontr_of_equivalence (elementsEquiv' Φ d).symm h2

/-! ### The special resolution functors -/

section Model

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.SpecialResolution StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
  StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

variable {M : Type u} [Category.{v} M] [ModelCategory M] [HasColimitsOfSize.{0, 0} M]
  [HasLimitsOfSize.{0, 0} M] [SimplicialCategory M]
  (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))

/-- An object of `𝓜_cf` as a bifibrant object. -/
abbrev bfo (X : McfS M) : BifibrantObject M := ⟨X.obj, X.property.1, X.property.2⟩

/-- The cosimplicial resolution `X^•`. -/
noncomputable abbrev Xr (X : McfS M) : SimplexCategory ⥤ M := (coRes ffd₁).obj (bfo X)

/-- The augmentation `εₙ : Xⁿ → X`. -/
noncomputable abbrev aug (X : McfS M) (n : SimplexCategory) : (Xr ffd₁ X).obj n ⟶ X.obj :=
  ((coAug ffd₁).app (bfo X)).app n

omit [SimplicialCategory M] in
lemma aug_nat (X : McfS M) {n n' : SimplexCategory} (α : n ⟶ n') :
    (Xr ffd₁ X).map α ≫ aug ffd₁ X n' = aug ffd₁ X n :=
  (((coAug ffd₁).app (bfo X)).naturality α).trans (Category.comp_id _)

/-- The level `Xⁿ` as an object of `𝓜_cf`. -/
noncomputable def xObj (X : McfS M) (n : SimplexCategory) : McfS M :=
  (⟨(Xr ffd₁ X).obj n, coRes_level_isCofibrant ffd₁ (bfo X) n,
    coRes_level_isFibrant ffd₁ (bfo X) n⟩ : (cfProperty M).FullSubcategory)

/-- **The functor `x : Δ ⥤ S_X`** defined by the augmentations. -/
noncomputable def xF (X : McfS M) : SimplexCategory ⥤ SX (TFcf M) X where
  obj n := ⟨Over.mk (InducedCategory.homMk (aug ffd₁ X n) : xObj ffd₁ X n ⟶ X),
    coAug_app_trivialFibration ffd₁ (bfo X) n⟩
  map α := ObjectProperty.homMk (Over.homMk
    (InducedCategory.homMk ((Xr ffd₁ X).map α) : xObj ffd₁ X _ ⟶ xObj ffd₁ X _)
    (InducedCategory.hom_ext (aug_nat ffd₁ X α)))
  map_id n := by
    apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext; apply InducedCategory.hom_ext
    exact (Xr ffd₁ X).map_id n
  map_comp α β := by
    apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext; apply InducedCategory.hom_ext
    exact (Xr ffd₁ X).map_comp α β

/-- The augmentation vertex `Δ[0] ⟶ Hom(X^•, X)`. -/
noncomputable def augVtx (X : McfS M) : Δ[0] ⟶ homCosimp (Xr ffd₁ X) X.obj where
  app n := TypeCat.ofHom fun _ => (aug ffd₁ X n.unop : (Xr ffd₁ X).obj n.unop ⟶ X.obj)
  naturality n n' θ := by
    ext t
    exact (aug_nat ffd₁ X θ.unop).symm

variable {ffd₁} in
/-- `L_p`, the simplicial set `n ↦ Hom_{S_X}(x[n], p)`. -/
noncomputable abbrev Lx (X : McfS M) (p : SX (TFcf M) X) : SSet.{v} :=
  (xF ffd₁ X).op ⋙ coyoneda.obj (op (op p))

/-- `L_p ⟶ Hom(X^•, U)`, `h ↦ h`. -/
noncomputable def LxToHom (X : McfS M) (p : SX (TFcf M) X) :
    Lx (ffd₁ := ffd₁) X p ⟶ homCosimp (Xr ffd₁ X) p.obj.left.obj where
  app n := TypeCat.ofHom fun h =>
    ((h : op p ⟶ op ((xF ffd₁ X).obj n.unop)).unop.hom.left.hom :
      (Xr ffd₁ X).obj n.unop ⟶ p.obj.left.obj)
  naturality _ _ _ := by ext; rfl

/-- **`L_p` is the fibre of `Hom(X^•, U) → Hom(X^•, X)` over the augmentation.** -/
theorem isPullback_Lx (X : McfS M) (p : SX (TFcf M) X) :
    IsPullback (LxToHom ffd₁ X p) (toPt (Lx (ffd₁ := ffd₁) X p))
      (homCosimpMapR (Xr ffd₁ X) p.obj.hom.hom) (augVtx ffd₁ X) := by
  have w : LxToHom ffd₁ X p ≫ homCosimpMapR (Xr ffd₁ X) p.obj.hom.hom =
      toPt (Lx (ffd₁ := ffd₁) X p) ≫ augVtx ffd₁ X := by
    ext n h
    change ((h : op p ⟶ op ((xF ffd₁ X).obj n.unop)).unop.hom.left ≫ p.obj.hom).hom =
      aug ffd₁ X n.unop
    exact congrArg InducedCategory.Hom.hom (Over.w (h : op p ⟶ op ((xF ffd₁ X).obj n.unop)).unop.hom)
  refine PointedSimplicialSetModel.isPullback_of_app w fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun f => NatTrans.app f n) w, fun h₁ h₂ ⟨e, _⟩ => ?_, fun x t hx => ?_⟩
  · apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext; apply InducedCategory.hom_ext
    exact e
  · refine ⟨(ObjectProperty.homMk (Over.homMk (InducedCategory.homMk x :
        xObj ffd₁ X n.unop ⟶ p.obj.left) (InducedCategory.hom_ext hx)) :
        (xF ffd₁ X).obj n.unop ⟶ p).op, rfl, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- **`L_p` is weakly contractible**: `L_p → Δ[0]` is a trivial fibration. -/
theorem wcontr_Lx (X : McfS M) (p : SX (TFcf M) X) : WContr (Lx (ffd₁ := ffd₁) X p) := by
  have : IsCofibrant (show ReedyDiagram reedy M from Xr ffd₁ X) := coRes_isCofibrant ffd₁ (bfo X)
  have hp : trivialFibrations M p.obj.hom.hom := p.property
  have : Fibration p.obj.hom.hom := (fibration_iff _).2 hp.1
  have : WeakEquivalence p.obj.hom.hom := (weakEquivalence_iff _).2 hp.2
  have h := rlp_I_homCosimpMapR (show ReedyDiagram reedy M from Xr ffd₁ X) p.obj.hom.hom
  exact weak_of_rlp_I ((SSet.modelCategoryQuillen.I.rlp).of_isPullback (isPullback_Lx ffd₁ X p) h)


/-- The simplicial resolution `Y_•`. -/
noncomputable abbrev Yr (Y : McfS M) : SimplexCategoryᵒᵖ ⥤ M := (simpRes ffd₂).obj (bfo Y)

/-- The coaugmentation `ηₙ : Y → Yₙ`. -/
noncomputable abbrev coaug (Y : McfS M) (n : SimplexCategoryᵒᵖ) : Y.obj ⟶ (Yr ffd₂ Y).obj n :=
  ((simpCoaug ffd₂).app (bfo Y)).app n

omit [SimplicialCategory M] in
lemma coaug_nat (Y : McfS M) {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') :
    coaug ffd₂ Y n ≫ (Yr ffd₂ Y).map θ = coaug ffd₂ Y n' :=
  (((simpCoaug ffd₂).app (bfo Y)).naturality θ).symm.trans (Category.id_comp _)

/-- The level `Yₙ` as an object of `𝓜_cf`. -/
noncomputable def yObj (Y : McfS M) (n : SimplexCategoryᵒᵖ) : McfS M :=
  (⟨(Yr ffd₂ Y).obj n, simpRes_level_isCofibrant ffd₂ (bfo Y) n,
    simpRes_level_isFibrant ffd₂ (bfo Y) n⟩ : (cfProperty M).FullSubcategory)

/-- **The functor `y : Δᵒᵖ ⥤ T_Y`** defined by the coaugmentations. -/
noncomputable def yF (Y : McfS M) : SimplexCategoryᵒᵖ ⥤ TY (TCcf M) Y where
  obj n := ⟨Under.mk (InducedCategory.homMk (coaug ffd₂ Y n) : Y ⟶ yObj ffd₂ Y n),
    simpCoaug_app_trivialCofibration ffd₂ (bfo Y) n⟩
  map θ := ObjectProperty.homMk (Under.homMk
    (InducedCategory.homMk ((Yr ffd₂ Y).map θ) : yObj ffd₂ Y _ ⟶ yObj ffd₂ Y _)
    (InducedCategory.hom_ext (coaug_nat ffd₂ Y θ)))
  map_id n := by
    apply ObjectProperty.hom_ext; apply Under.UnderMorphism.ext; apply InducedCategory.hom_ext
    exact (Yr ffd₂ Y).map_id n
  map_comp α β := by
    apply ObjectProperty.hom_ext; apply Under.UnderMorphism.ext; apply InducedCategory.hom_ext
    exact (Yr ffd₂ Y).map_comp α β

/-- The coaugmentation vertex `Δ[0] ⟶ Hom(Y, Y_•)`. -/
noncomputable def coaugVtx (Y : McfS M) : Δ[0] ⟶ homSimp Y.obj (Yr ffd₂ Y) where
  app n := TypeCat.ofHom fun _ => (coaug ffd₂ Y n : Y.obj ⟶ (Yr ffd₂ Y).obj n)
  naturality n n' θ := by
    ext t
    exact (coaug_nat ffd₂ Y θ).symm

variable {ffd₂} in
/-- `L_j`, the simplicial set `n ↦ Hom_{T_Y}(j, y[n])`. -/
noncomputable abbrev Ly (Y : McfS M) (j : TY (TCcf M) Y) : SSet.{v} :=
  yF ffd₂ Y ⋙ coyoneda.obj (op j)

/-- `L_j ⟶ Hom(V, Y_•)`, `h ↦ h`. -/
noncomputable def LyToHom (Y : McfS M) (j : TY (TCcf M) Y) :
    Ly (ffd₂ := ffd₂) Y j ⟶ homSimp j.obj.right.obj (Yr ffd₂ Y) where
  app n := TypeCat.ofHom fun h =>
    ((h : j ⟶ (yF ffd₂ Y).obj n).hom.right.hom : j.obj.right.obj ⟶ (Yr ffd₂ Y).obj n)
  naturality _ _ _ := by ext; rfl

/-- **`L_j` is the fibre of `Hom(V, Y_•) → Hom(Y, Y_•)` over the coaugmentation.** -/
theorem isPullback_Ly (Y : McfS M) (j : TY (TCcf M) Y) :
    IsPullback (LyToHom ffd₂ Y j) (toPt (Ly (ffd₂ := ffd₂) Y j))
      (homSimpMapL j.obj.hom.hom (Yr ffd₂ Y)) (coaugVtx ffd₂ Y) := by
  have w : LyToHom ffd₂ Y j ≫ homSimpMapL j.obj.hom.hom (Yr ffd₂ Y) =
      toPt (Ly (ffd₂ := ffd₂) Y j) ≫ coaugVtx ffd₂ Y := by
    ext n h
    change (j.obj.hom ≫ (h : j ⟶ (yF ffd₂ Y).obj n).hom.right).hom = coaug ffd₂ Y n
    exact congrArg InducedCategory.Hom.hom (Under.w (h : j ⟶ (yF ffd₂ Y).obj n).hom)
  refine PointedSimplicialSetModel.isPullback_of_app w fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun f => NatTrans.app f n) w, fun h₁ h₂ ⟨e, _⟩ => ?_, fun x t hx => ?_⟩
  · apply ObjectProperty.hom_ext; apply Under.UnderMorphism.ext; apply InducedCategory.hom_ext
    exact e
  · refine ⟨(ObjectProperty.homMk (Under.homMk (InducedCategory.homMk x :
        j.obj.right ⟶ yObj ffd₂ Y n) (InducedCategory.hom_ext hx)) :
        j ⟶ (yF ffd₂ Y).obj n), rfl, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- **`L_j` is weakly contractible**: `L_j → Δ[0]` is a trivial fibration. -/
theorem wcontr_Ly (Y : McfS M) (j : TY (TCcf M) Y) : WContr (Ly (ffd₂ := ffd₂) Y j) := by
  have : IsFibrant (show ReedyDiagram reedyOp M from Yr ffd₂ Y) := simpRes_isFibrant ffd₂ (bfo Y)
  have hj : trivialCofibrations M j.obj.hom.hom := j.property
  have : Cofibration j.obj.hom.hom := (cofibration_iff _).2 hj.1
  have : WeakEquivalence j.obj.hom.hom := (weakEquivalence_iff _).2 hj.2
  have h := rlp_I_homSimpMapL j.obj.hom.hom (show ReedyDiagram reedyOp M from Yr ffd₂ Y)
  exact weak_of_rlp_I ((SSet.modelCategoryQuillen.I.rlp).of_isPullback (isPullback_Ly ffd₂ Y j) h)

/-- **Contractible undercategories of the special resolution functors.** For the chosen special resolutions of
bifibrant `X`, `Y` (factorizations `ffd₁`, `ffd₂`): `xᵒᵖ : Δᵒᵖ ⥤ S_Xᵒᵖ` and `y : Δᵒᵖ ⥤ T_Y`
have weakly contractible undercategories at every object, and so does their product
`u = xᵒᵖ × y : (Δᵒᵖ)² ⥤ S_Xᵒᵖ × T_Y`. -/
theorem special_resolution_comma_contractibility (X Y : McfS M) :
    (∀ p : SX (TFcf M) X, WContr (nerve (StructuredArrow (op p) (xF ffd₁ X).op))) ∧
    (∀ j : TY (TCcf M) Y, WContr (nerve (StructuredArrow j (yF ffd₂ Y)))) ∧
    (∀ (p : SX (TFcf M) X) (j : TY (TCcf M) Y),
      WContr (nerve (StructuredArrow (op p, j) ((xF ffd₁ X).op.prod (yF ffd₂ Y))))) := by
  have hx : ∀ p : SX (TFcf M) X, WContr (nerve (StructuredArrow (op p) (xF ffd₁ X).op)) :=
    fun p => wcontr_sa _ _ (wcontr_Lx ffd₁ X p)
  have hy : ∀ j : TY (TCcf M) Y, WContr (nerve (StructuredArrow j (yF ffd₂ Y))) :=
    fun j => wcontr_sa _ _ (wcontr_Ly ffd₂ Y j)
  refine ⟨hx, hy, fun p j => ?_⟩
  exact wcontr_of_equivalence (StructuredArrow.prodEquivalence _ _ _ _)
    (wcontr_nerve_prod _ _ (hx p) (hy j))

end Model

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SpecialCommaU
