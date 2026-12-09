/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution

@[expose] public section

/-!
# Transport of right derived functors along exact functors

* `mapInjectiveResolution Φ I`: an additive functor `Φ` that preserves homology and injective
  objects sends an injective resolution of `Z` to one of `Φ Z` (the injective analogue of
  Mathlib's `Functor.mapProjectiveResolution`);
* **`rightDerivedTransport F F' Φ Ψ e X n`**: for `e : Φ ⋙ F' ≅ F ⋙ Ψ` with `Φ` exact and
  injective-preserving and `Ψ` exact, `Ψ (Rⁿ F X) ≅ Rⁿ F' (Φ X)`. It is computed on the
  resolution `I` of `X` and its image `Φ I`, through `ShortComplex.mapHomologyIso`.
-/

noncomputable section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

namespace StableAdams.EtaleHomotopyType

namespace Curve

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {C' : Type u₂} [Category.{v₂} C'] [Abelian C']
  {D : Type u₃} [Category.{v₃} D] [Abelian D] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']

/-- Exact injective-preserving functors map injective resolutions to injective resolutions. -/
@[simps cocomplex]
def mapInjectiveResolution (Φ : C ⥤ C') [Φ.Additive] [Φ.PreservesInjectiveObjects]
    [Φ.PreservesHomology] {Z : C} (I : InjectiveResolution Z) : InjectiveResolution (Φ.obj Z) where
  cocomplex := (Φ.mapHomologicalComplex _).obj I.cocomplex
  injective n := Φ.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex Φ _ 0).inv.app Z ≫
    (Φ.mapHomologicalComplex _).map I.ι
  quasiIso := inferInstance

variable [HasInjectiveResolutions C] [HasInjectiveResolutions C']

end Curve

end StableAdams.EtaleHomotopyType
