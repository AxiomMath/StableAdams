module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.NormalizedRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.NormalizationQuotient

@[expose] public section

/-!
# The prescribed `η` as a transformation of unbased functors

* `strOf X`: the structure map of a simplicial complex scheme to the constant `Spec ℂ`, compatible
  with all `ℂ`-linear maps (`strOf_natural`);
* `ptsE C : LFTSimp ⥤ SSet.{1}`, `X ↦ ulift C(X(ℂ))` (the unbased complex points followed by `C`,
  on all `ℂ`-linear maps);
* `etaNat pp : ptsE C ⟶ toDom ⋙ etE0 Ω C`, the prescribed `η` of `PointsToEtaleType` at every
  object (`etaNat_app`), natural by `eta_natural`.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
 MonoidalClosed

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat

/-! ### Transformations of the unbased functor -/

/-! ### The prescribed `η` as a transformation of unbased functors -/

section eta

open StableAdams.EtaleHomotopyType PointsToEtaleType

/-- The structure map of a simplicial complex scheme to the constant `Spec ℂ`. -/
noncomputable def strOf (X : LFTSimp) :
    und X ⟶ (SimplicialObject.const Scheme.{0}).obj (Spec (.of ℂ)) where
  app n := (X.obj.obj n).hom
  naturality _ _ α := by
    change (X.obj.map α).left ≫ (X.obj.obj _).hom = (X.obj.obj _).hom ≫ 𝟙 _
    rw [Over.w, Category.comp_id]

lemma strOf_natural {X Y : LFTSimp} (f : X ⟶ Y) : (toDom.map f).hom ≫ strOf Y = strOf X := by
  ext n : 2
  exact Over.w (f.hom.app n)

variable (C : SSet.{0} ⥤ SSet.{0})

/-- **The unbased complex points followed by `C`**, on all `ℂ`-linear maps. -/
noncomputable def ptsE : LFTSimp ⥤ SSet.{1} where
  obj X := srcC C (complexPoints ℂ (und X) (strOf X))
  map f := SSet.uliftFunctor.map (C.map (pointsMap (toDom.map f).hom (strOf_natural f)))
  map_id X := by
    have : pointsMap (toDom.map (𝟙 X)).hom (strOf_natural (𝟙 X)) = 𝟙 _ := by
      ext n s; exact Subtype.ext (Category.comp_id _)
    erw [this, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    have : pointsMap (toDom.map (f ≫ g)).hom (strOf_natural (f ≫ g)) =
        pointsMap (toDom.map f).hom (strOf_natural f) ≫ pointsMap (toDom.map g).hom (strOf_natural g) := by
      ext n s; exact Subtype.ext (Category.assoc _ _ _).symm
    erw [this, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

variable {Ω : Type} [Field Ω] {C} (pp : ProductPairing C)

/-- **`η` as a transformation of unbased functors** `ptsE C ⟶ toDom ⋙ Ét_C` on `LFTSimp`. -/
noncomputable def etaNat : ptsE C ⟶ toDom ⋙ etE0 Ω C where
  app X := eta (Ω := Ω) pp (und X) (strOf X)
  naturality _ _ f := (eta_natural (Ω := Ω) pp (toDom.map f).hom (strOf_natural f)).symm

lemma etaNat_app (X : LFTSimp) : (etaNat (Ω := Ω) pp).app X = eta (Ω := Ω) pp (und X) (strOf X) := rfl

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P)

end eta

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
