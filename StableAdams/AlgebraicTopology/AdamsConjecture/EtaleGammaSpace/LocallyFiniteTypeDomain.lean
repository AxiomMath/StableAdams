module

public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.SpecField
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingModel
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The locally-finite-type domain and the unbased functor `Ét_C`

* `LFTSimp`: simplicial complex schemes (simplicial objects of `Over specC`) locally of finite type
  over `Spec ℂ` in every degree, with the `ℂ`-linear maps (the full subcategory of
  `SimplicialObject (Over specC)`);
* `EtDom`: the same objects with **all** maps of the underlying simplicial schemes (so field
  automorphisms of `ℂ`, which are not `ℂ`-linear, are morphisms); `toDom : LFTSimp ⥤ EtDom`
  forgets `ℂ`-linearity (faithful, identity on objects);
* every degree of an object of `EtDom` is locally noetherian (from local finite type over `Spec ℂ`);
* `etE0 Ω C : EtDom ⥤ SSet.{1}`, `X ↦ Map(K, ét_C(X))` with `K = ét_C(Spec ℂ)`, for the
  strictly functorial poset-model `ét_C` (`StableAdams.EtaleHomotopyType.etC/etMap`) and any field `Ω` and
  coefficient functor `C : SSet.{0} ⥤ SSet.{0}`. No property of `C` is used here;
* `termSimp`: the terminal simplicial complex scheme `Spec ℂ`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  MonoidalClosed

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

/-- Local finite type over `Spec ℂ` in every simplicial degree. -/
def IsLFT : ObjectProperty (SimplicialObject (Over specC)) :=
  fun X => ∀ n, LocallyOfFiniteType (X.obj n).hom

/-- Simplicial complex schemes locally of finite type in every degree, with `ℂ`-linear maps. -/
abbrev LFTSimp := IsLFT.FullSubcategory

/-- The underlying simplicial scheme. -/
noncomputable abbrev und (X : LFTSimp) : SimplicialObject Scheme.{0} := X.obj ⋙ Over.forget specC

/-- **The domain**: simplicial complex schemes locally of finite type in every degree, with all maps
of the underlying simplicial schemes. -/
abbrev EtDom := InducedCategory (SimplicialObject Scheme.{0}) und

/-- An object of the domain. -/
abbrev EtDom.of (X : SimplicialObject (Over specC)) (h : ∀ n, LocallyOfFiniteType (X.obj n).hom) : EtDom :=
  (⟨X, h⟩ : LFTSimp)

/-- The underlying simplicial scheme of an object of the domain. -/
noncomputable abbrev EtDom.U (X : EtDom) : SimplicialObject Scheme.{0} := und X

lemma EtDom.lft (X : EtDom) (n : SimplexCategoryᵒᵖ) : LocallyOfFiniteType ((X : LFTSimp).obj.obj n).hom :=
  (X : LFTSimp).property n

instance EtDom.isLocallyNoetherian (X : EtDom) (n : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((EtDom.U X).obj n) := by
  have := X.lft n
  exact LocallyOfFiniteType.isLocallyNoetherian ((X : LFTSimp).obj.obj n).hom

/-- Forgetting `ℂ`-linearity of maps. -/
noncomputable def toDom : LFTSimp ⥤ EtDom where
  obj X := X
  map f := InducedCategory.homMk (Functor.whiskerRight f.hom (Over.forget specC))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma toDom_map_hom {X Y : LFTSimp} (f : X ⟶ Y) :
    (toDom.map f).hom = Functor.whiskerRight f.hom (Over.forget specC) := rfl

instance : toDom.Faithful where
  map_injective {X Y} f g h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => Over.OverMorphism.ext ?_))
    exact congrArg (fun φ : toDom.obj X ⟶ toDom.obj Y => φ.hom.app n) h

/-- The terminal simplicial complex scheme `Spec ℂ`. -/
noncomputable def termSimp : SimplicialObject (Over specC) := (Functor.const _).obj (Over.mk (𝟙 specC))

/-! ### The unbased functor `E₀ = Ét_C` -/

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- `K = ét_C(Spec ℂ)`. -/
noncomputable abbrev Kt : SSet.{1} := StableAdams.EtaleHomotopyType.etC Ω C (constSpec ℂ)

/-- **The unbased functor `E₀ = Ét_C : X ↦ Map(K, ét_C(X))`** on the locally-finite-type domain and
all maps of simplicial schemes. -/
noncomputable def etE0 : EtDom ⥤ SSet.{1} where
  obj X := (ihom (Kt Ω C)).obj (StableAdams.EtaleHomotopyType.etC Ω C (EtDom.U X))
  map f := (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap C f.hom)
  map_id X := by
    show (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap C (𝟙 (EtDom.U X))) = 𝟙 _
    rw [StableAdams.EtaleHomotopyType.etMap_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    show (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap C (f.hom ≫ g.hom)) = _
    rw [← StableAdams.EtaleHomotopyType.etMap_comp, CategoryTheory.Functor.map_comp]

lemma etE0_map {X Y : EtDom} (f : X ⟶ Y) :
    (etE0 Ω C).map f = (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap C f.hom) := rfl

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
