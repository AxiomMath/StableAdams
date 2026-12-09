module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluation
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.AugmentationWeakEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.DegreewiseFree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The row-evaluation map `b : D(C, W) ⥤ S(C, W)` is homwise weak

For a relative
category `(C, W)` (`X : Cat.{u, u}`, `W` multiplicative) and objects `x, y`:

* `Lq X W x y`: the bisimplicial set `(q, p) ↦ R_q C[(R_q W)⁻¹](x, y)`, discrete in `p`, with the
  degree operators induced by `R(θ)` on localizations (`DegreewiseStandardLocalization.StdLoc.Lop`);
* `rho X W x y : (q ↦ H(R_q C, R_q W)(x, y)) ⟶ Lq X W x y`: actual row evaluation in each degree
  (`FreeFactorHammockSplitting.RE.evMap`), a map of bisimplicial sets since the row evaluations commute with all
  simplex operators (`DegreewiseStandardLocalization.StdLoc.evRow_rmap`);
* each row `rho.app q` is weak (`FreeResolutionHammockComparison.FreeDeg.weak_evMap_deg`: `R_q C` is free and `R_q W` the
  free factor on the marked generators, then `FreeFactorHammockSplitting.FF.free_factor_hammock_row_evaluation_weak`);
* the diagonal of `rho` is weak (`Diagonal.diag_weakEquivalence_of_levelwise`);
* `bFun_eq_diag`: the diagonal of `rho` *is* the actual map `b` on `D(C,W)(x,y)`, the diagonal of
  `Lq` being the standard localization hom `S(C,W)(x,y)`;
* `weak_bFun`: `b` is weak on every hom simplicial set.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.BW

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordFamily StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **The bisimplicial set** `(q, p) ↦ R_q C[(R_q W)⁻¹](x, y)` (discrete in `p`). -/
def Lq (x y : RC X) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj q := disc (((markR X W).U q.unop.len).Q.obj (toDeg _ x) ⟶
    ((markR X W).U q.unop.len).Q.obj (toDeg _ y))
  map {q q'} θ :=
    { app _ := TypeCat.ofHom fun f => (Lop (markR X W) θ.unop).map f
      naturality _ _ _ := rfl }
  map_id q := by
    ext k f
    exact Lop_id_map (markR X W) _ f
  map_comp f g := by
    ext k w
    exact Lop_comp_map (markR X W) g.unop f.unop w

/-- **Row evaluation in every degree**, a map of bisimplicial sets. -/
def rho (x y : RC X) : Hq (markR X W) x y ⟶ Lq X W x y where
  app q := evMap ((markR X W).U q.unop.len) (toDeg _ x) (toDeg _ y)
  naturality {q q'} θ := by
    ext k w
    exact evRow_rmap (opF θ.unop) ((markR X W).compat θ.unop) 0 w

/-- **Each row is weak.** -/
lemma weak_rho_app (x y : RC X) (q : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence ((rho X W x y).app q) :=
  FreeDeg.weak_evMap_deg X W q.unop.len (toDeg _ x) (toDeg _ y)

/-- **The diagonal of the row evaluations is weak.** -/
theorem weak_diag_rho (x y : RC X) : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (rho X W x y)) :=
  Diagonal.diag_weakEquivalence_of_levelwise _ (weak_rho_app X W x y)

/-- The diagonal of `Lq` is the standard localization hom `S(C, W)(x, y)`. -/
def e3 (x y : SC X W) :
    Bisimplicial.diag.obj (Lq X W x y) ⟶ SimplicialCategory.sHom x y where
  app _ := TypeCat.ofHom fun f => f
  naturality _ _ _ := rfl

/-- **The adapter**: `b` on `D(C,W)(x,y)` is the diagonal of the degreewise row evaluations. -/
lemma bFun_eq_diag (x y : DC X W) :
    (bFun (markR X W)).map x y =
      AugW.e1 X W x y ≫ Bisimplicial.diag.map (rho X W x y) ≫ e3 X W x y := by
  ext n w
  rfl

/-- **Part `b`**: the row-evaluation map `b : D(C, W) ⥤ S(C, W)` is weak on every hom simplicial
set. -/
theorem weak_bFun (x y : DC X W) :
    SSetW.IsWeakEquivalence ((bFun (markR X W)).map x y) := by
  rw [bFun_eq_diag]
  refine (AugW.weak_of_bijective_app _ fun _ => Function.bijective_id).comp
    ((weak_diag_rho X W x y).comp ?_)
  exact AugW.weak_of_bijective_app _ fun _ => Function.bijective_id

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.BW
