module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Basic
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeWeakRetraction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordinary source maps `ℓ : N C ⟶ L(C, W)` are strictly natural

For a relative category `(C, W)` the ordinary source map `ℓ_W : N C ⟶ L(C, W) = N_hc Q H(C, W)`
(`ell`: the forward-column functor `C ⥤ H(C, W)_0`, the ordinary-to-coherent nerve map, the unit of
`Q`). For every relative functor `F`,

`ell_natural : N(F) ≫ ℓ_V = ℓ_W ≫ L F`

strictly.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type (max u v)} [Category.{v} D] {V : MorphismProperty D} [V.IsMultiplicative]

variable (W) in
/-- **The ordinary source map** `ℓ_W : N C ⟶ N_hc Q H(C, W)`. -/
def ell : nerve C ⟶ LL W :=
  { app := fun _ => TypeCat.ofHom fun x => x ⋙ toH0 W
    naturality := fun _ _ _ => rfl } ≫
  MappingComplexComponents.nerveToCoherent (HCat W) ≫ StableAdams.SectionedFibrationClassification.DiscreteHc.hcMap (unit (HCat W))

/-- `N(F) : N C ⟶ N D`. -/
def nerveF (F : C ⥤ D) : nerve C ⟶ nerve D where
  app _ := TypeCat.ofHom fun x => x ⋙ F
  naturality _ _ _ := rfl

/-- `H(F)` sends the forward column of `f` to the forward column of `F f`. -/
lemma hFun_toH0' (F : C ⥤ D) (hF : W ≤ V.inverseImage F) {X Y : C} (f : X ⟶ Y) :
    (MappingComplexComponents.HammockDK.hFun F hF).map ((toH0 W).map f) = (toH0 V).map (F.map f) := by
  apply Subtype.ext
  change norm (wordMap F hF (norm (singleFwd f))) = norm (singleFwd (F.map f))
  rw [norm_map_norm]
  exact congrArg HammockColumnNormalization.Hammock.norm (DegreewiseHammockComparison.Hammock.wordMap_colWord F hF 0 f)

/-- **The source square commutes strictly**: `N(F) ≫ ℓ_V = ℓ_W ≫ L F`. -/
theorem ell_natural (F : C ⥤ D) (hF : W ≤ V.inverseImage F) :
    nerveF F ≫ ell V = ell W ≫ LMap F hF := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  change (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain ((x ⋙ F) ⋙ toH0 V)) i j ≫ η.app _) ≫ 𝟙 _ =
    (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain (x ⋙ toH0 W)) i j ≫ η.app _) ≫
      ProperModelDerivedPullback.Qo.map (homMap F hF _ _)
  rw [Category.comp_id, Category.assoc, ← η.naturality]
  by_cases h : i.as ≤ j.as
  · rw [MappingComplexComponents.chainMap_of_le _ h, MappingComplexComponents.chainMap_of_le _ h]
    have key : ∀ {a b : C} (g : a ⟶ b),
        toUnit (sHom i j) ≫ eHomEquiv SSet.{max u v} ((toH0 V).map (F.map g)) =
          (toUnit (sHom i j) ≫ eHomEquiv SSet.{max u v} ((toH0 W).map g)) ≫ homMap F hF a b := by
      intro a b g
      refine (congrArg (fun w => toUnit (sHom i j) ≫ eHomEquiv SSet.{max u v} w)
        (hFun_toH0' F hF g)).symm.trans ?_
      refine (congrArg (fun t => toUnit (sHom i j) ≫ t)
        (MappingComplexComponents.HammockDK.eHomEquiv_homMap F hF ((toH0 W).map g))).symm.trans ?_
      exact (Category.assoc _ _ _).symm
    have e1 : (MappingComplexComponents.uliftChain ((x ⋙ F) ⋙ toH0 V)).map (homOfLE h) =
        (toH0 V).map (F.map (x.map (homOfLE (show i.as.down ≤ j.as.down from h)))) := rfl
    have e2 : (MappingComplexComponents.uliftChain (x ⋙ toH0 W)).map (homOfLE h) =
        (toH0 W).map (x.map (homOfLE (show i.as.down ≤ j.as.down from h))) := rfl
    rw [e1, e2]
    exact (congrArg (fun t => t ≫ η.app _) (key _)).trans (Category.assoc _ _ _)
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

end StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
