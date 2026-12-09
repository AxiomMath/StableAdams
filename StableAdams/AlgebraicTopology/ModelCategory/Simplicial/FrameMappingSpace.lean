module

public import StableAdams.AlgebraicTopology.SimplicialCategory.MappingComplexEdge
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.CoherentTensor
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.TensorFrame
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.MappingSpaceInvariance
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.BrownInvariance
public import StableAdams.AlgebraicTopology.SimplicialNerve.OrdinaryNerveMap

@[expose] public section

/-!
# Mapping complexes of bifibrant objects are Kan complexes

* `locallyKan_McfS`: for a model category `M` with simplicial model data
  `D : SimplicialModelData M`, every mapping complex of `𝓜_cf` (`McfS M`) is a Kan complex (SM7);
* `whiskerLeft_comp_eq`: for `f : Y ⟶ Y'` in a simplicial category, the two maps
  `Map(X, Y) ⊗ Map(Y', Z) ⟶ Map(X, Z)`, postcomposing the first factor with `f` or precomposing
  the second factor with `f` before the enriched composition, agree.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory Opposite
  Simplicial SimplicialCategory EnrichedCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

open SimplicialModelFunctionComplex PuncturedCellRetraction PuncturedCellRetraction.SimplicialModelData

section Model

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

/-- **`𝓜_cf` is locally Kan.** -/
theorem locallyKan_McfS (D : SimplicialModelData M) (X Y : McfS M) :
    SSet.KanComplex (sHom (C := McfS M) X Y) := by
  have : IsCofibrant X.obj := X.property.1
  have : IsFibrant Y.obj := Y.property.2
  exact kanComplex_sHom D X.obj Y.obj

variable (D : ProperModelDerivedPullback.SimplicialModelData' M)

end Model

/-! ### Enriched composition and middle whiskering -/

section Whisker

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Whiskering in the middle: composing after `f` on the left factor equals composing before `f`
on the right factor. -/
lemma whiskerLeft_comp_eq {X Y Y' Z : C} (f : Y ⟶ Y') :
    eHomWhiskerLeft SSet.{v} X f ▷ sHom Y' Z ≫ eComp SSet.{v} X Y' Z =
      sHom X Y ◁ eHomWhiskerRight SSet.{v} f Z ≫ eComp SSet.{v} X Y Z := by
  have h : (ρ_ (sHom X Y)).inv ▷ sHom Y' Z ≫ (sHom X Y ◁ eHomEquiv SSet.{v} f) ▷ sHom Y' Z ≫
      (α_ (sHom X Y) (sHom Y Y') (sHom Y' Z)).hom =
      sHom X Y ◁ (λ_ (sHom Y' Z)).inv ≫ sHom X Y ◁ (eHomEquiv SSet.{v} f ▷ sHom Y' Z) := by
    monoidal
  simp only [eHomWhiskerLeft, eHomWhiskerRight, comp_whiskerRight, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]
  rw [← e_assoc']
  calc _ = ((ρ_ (sHom X Y)).inv ▷ sHom Y' Z ≫ (sHom X Y ◁ eHomEquiv SSet.{v} f) ▷ sHom Y' Z ≫
      (α_ (sHom X Y) (sHom Y Y') (sHom Y' Z)).hom) ≫
        sHom X Y ◁ eComp SSet.{v} Y Y' Z ≫ eComp SSet.{v} X Y Z := by
        simp only [Category.assoc]
    _ = _ := by rw [h]; simp only [Category.assoc]

end Whisker

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
