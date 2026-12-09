module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.DegreewiseFactorization
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.RelativeHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.AugmentationWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.DegreewiseFree
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of degreewise localizations of degreewise free pairs

Generic. For simplicial categories `C, C'` (`Type u`, `Category.{u}`) with degreewise markings
`M, M'` and a simplicial functor `F : C ⥤ C'` carrying `M` into `M'` (`MarkF`):

* `bW_weak`: if in every degree the row evaluation `H(C_q, U_q)(x, y) → C_q[U_q⁻¹](x, y)` is weak
  (e.g. `(C_q, U_q)` a free category with a free factor), then the row evaluation
  `b : D(C, U) ⥤ S(C, U)` is homwise weak (the generic form of `weak_bFun`);
* `relSF F hF`: `F` as a relative simplicial functor; `DMap_eq_HqMap`: `D(F)` on a hom is
  the diagonal of the degreewise hammock map;
* **`SMap_weak`**: if `F` is bijective on objects, homwise weak, homwise weak on the marked
  sub-simplicial sets, and both sides have weak degreewise row evaluations, then
  `S(F) : S(C, U) ⥤ S(C', U')` is homwise weak;
* **`sigmaM_weak_of_row`**: the instance `F = σ_C`'s adjunct `𝔖 N C ⥤ R_• C`, for any admissible
  marking `M` of `𝔖 N C`: `σ_M` is homwise weak as soon as the degreewise row evaluations of
  `(𝔖 N C_q, M_q)` are weak and `σ` is weak on the marked homs.

Only explicit homwise weak maps are used; no universal property of
the hammock or standard localization.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordFamily StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat

section BGen

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)

/-- **The bisimplicial set** `(q, p) ↦ C_q[U_q⁻¹](x, y)` (discrete in `p`). -/
def LqG (x y : C) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q := disc ((M.U q.unop.len).Q.obj (toDeg _ x) ⟶ (M.U q.unop.len).Q.obj (toDeg _ y))
  map {q q'} θ :=
    { app _ := TypeCat.ofHom fun f => (Lop M θ.unop).map f
      naturality _ _ _ := rfl }
  map_id q := by
    ext k f
    exact Lop_id_map M _ f
  map_comp f g := by
    ext k w
    exact Lop_comp_map M g.unop f.unop w

/-- **Row evaluation in every degree**, a map of bisimplicial sets. -/
def rhoG (x y : C) : Hq M x y ⟶ LqG M x y where
  app q := evMap (M.U q.unop.len) (toDeg _ x) (toDeg _ y)
  naturality {q q'} θ := by
    ext k w
    exact evRow_rmap (opF θ.unop) (M.compat θ.unop) 0 w

/-- `D(C, U)(x, y)` compared with the diagonal of `q ↦ H(C_q, U_q)(x, y)`. -/
def e1G (x y : DCatM M) :
    SimplicialCategory.sHom x y ⟶ Bisimplicial.diag.obj (Hq M (show C from x) (show C from y)) where
  app _ := TypeCat.ofHom fun w => w
  naturality _ _ θ := by
    ext w
    exact (RWord.map_restrict (opF θ.unop) (M.compat θ.unop) θ.unop w).symm

/-- The inverse comparison. -/
def e1G' (x y : DCatM M) :
    Bisimplicial.diag.obj (Hq M (show C from x) (show C from y)) ⟶ SimplicialCategory.sHom x y where
  app _ := TypeCat.ofHom fun w => w
  naturality _ _ θ := by
    ext w
    exact RWord.map_restrict (opF θ.unop) (M.compat θ.unop) θ.unop w

/-- The diagonal of `LqG` is the standard localization hom. -/
def e3G (x y : SCatM M) :
    Bisimplicial.diag.obj (LqG M (show C from x) (show C from y)) ⟶ SimplicialCategory.sHom x y where
  app _ := TypeCat.ofHom fun f => f
  naturality _ _ _ := rfl

lemma bFun_eq_diagG (x y : DCatM M) :
    (bFun M).map x y = e1G M x y ≫ Bisimplicial.diag.map (rhoG M _ _) ≫ e3G M x y := by
  ext n w
  rfl

/-- **Row evaluation `b : D(C, U) ⥤ S(C, U)` is homwise weak** as soon as every degreewise row
evaluation is weak. -/
theorem bW_weak
    (hrow : ∀ (q : ℕ) (x y : C), SSetW.IsWeakEquivalence (evMap (M.U q) (toDeg q x) (toDeg q y)))
    (x y : DCatM M) : SSetW.IsWeakEquivalence ((bFun M).map x y) := by
  rw [bFun_eq_diagG]
  refine (FreeResolutionHammockComparison.AugW.weak_of_bijective_app _ fun _ => Function.bijective_id).comp
    ((Diagonal.diag_weakEquivalence_of_levelwise _ fun q => hrow _ _ _).comp ?_)
  exact FreeResolutionHammockComparison.AugW.weak_of_bijective_app _ fun _ => Function.bijective_id

end BGen

section SGen

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] {M : DegMarking C}
  {C' : Type u} [Category.{u} C'] [SimplicialCategory C'] {M' : DegMarking C'}

/-- **A simplicial functor carrying the marking as a relative simplicial functor.** -/
def relSF (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) : RelSF M M' where
  obj := F.obj
  hom x y := F.map x y
  map_id q x := (degFun F q).map_id (toDeg q x)
  map_comp q _ _ _ f g := (degFun F q).map_comp f g
  rel q _ _ f hf := hF q f hf

lemma DMap_eq_HqMap (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) (x y : DCatM M) :
    (DMap F hF).map x y = e1G M x y ≫ Bisimplicial.diag.map (HqMap (relSF F hF) _ _) ≫
      e1G' M' ((DMap F hF).obj x) ((DMap F hF).obj y) := by
  ext n w
  rfl

/-- **Homotopy invariance of degreewise localizations of degreewise free pairs.** -/
theorem SMap_weak (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F)
    (hbij : Function.Bijective F.obj)
    (hUV : ∀ a b : C, SSetW.IsWeakEquivalence ((markedSFun (relSF F hF)).app a b))
    (hA : ∀ a b : C, SSetW.IsWeakEquivalence (F.map a b))
    (hrow : ∀ (q : ℕ) (x y : C), SSetW.IsWeakEquivalence (evMap (M.U q) (toDeg q x) (toDeg q y)))
    (hrow' : ∀ (q : ℕ) (x y : C'),
      SSetW.IsWeakEquivalence (evMap (M'.U q) (toDeg q x) (toDeg q y)))
    (x y : SCatM M) : SSetW.IsWeakEquivalence ((SMap F hF).map x y) := by
  have hD : SSetW.IsWeakEquivalence ((DMap F hF).map (show DCatM M from x) (show DCatM M from y)) := by
    rw [DMap_eq_HqMap]
    refine (FreeResolutionHammockComparison.AugW.weak_of_bijective_app _ fun _ => Function.bijective_id).comp
      ((degreewise_hammock_relative_homotopy_invariance (relSF F hF) hbij hUV hA _ _).comp ?_)
    exact FreeResolutionHammockComparison.AugW.weak_of_bijective_app _ fun _ => Function.bijective_id
  have h1 : SSetW.IsWeakEquivalence (((DMap F hF).comp SSet.{u} (bFun M')).map
      (show DCatM M from x) (show DCatM M from y)) :=
    hD.comp (bW_weak M' hrow' _ _)
  have h2 : SSetW.IsWeakEquivalence (((bFun M).comp SSet.{u} (SMap F hF)).map
      (show DCatM M from x) (show DCatM M from y)) := by
    rw [← DMap_b F hF]; exact h1
  exact SSetW.IsWeakEquivalence.of_comp_right (bW_weak M hrow _ _) h2

end SGen

section Sigma

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

variable (X : Cat.{u, u})

/-- `σ_C`'s adjunct is bijective on objects. -/
lemma sigmaAdj_obj_bijective : Function.Bijective (AdjunctDwyerKanEquivalence.sigmaAdj X).obj := by
  refine ⟨fun x y h => ?_, fun c =>
    ⟨ForgetEnrichment.of _ (Rig.mk (ComposableArrows.mk₀ (show X from c))), rfl⟩⟩
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  change x.obj 0 = y.obj 0 at h
  have : x = y := ComposableArrows.ext₀ h
  rw [this]

variable {X} {W : MorphismProperty X} [W.IsMultiplicative] (M : DegMarking (RigS (nerve X)))
  (hσ : MarkF M (markR X W) (AdjunctDwyerKanEquivalence.sigmaAdj X))

/-- **`σ_M : S(𝔖NC, M) ⥤ S(C, W)` is homwise weak** as soon as `(𝔖NC_q, M_q)` has weak row
evaluations in every degree and `σ` is weak on the marked homs. -/
theorem sigmaM_weak_of_row
    (hrow : ∀ (q : ℕ) (x y : RigS (nerve X)),
      SSetW.IsWeakEquivalence (evMap (M.U q) (toDeg q x) (toDeg q y)))
    (hUV : ∀ a b : RigS (nerve X),
      SSetW.IsWeakEquivalence ((markedSFun (relSF (AdjunctDwyerKanEquivalence.sigmaAdj X) hσ)).app a b))
    (a b : SCatM M) : SSetW.IsWeakEquivalence ((sigmaM M hσ).map a b) :=
  SMap_weak _ hσ (sigmaAdj_obj_bijective X) hUV (AdjunctDwyerKanEquivalence.sigmaAdj_weak X) hrow
    (fun q _ _ => FreeResolutionHammockComparison.FreeDeg.weak_evMap_deg X W q _ _) a b

end Sigma

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
