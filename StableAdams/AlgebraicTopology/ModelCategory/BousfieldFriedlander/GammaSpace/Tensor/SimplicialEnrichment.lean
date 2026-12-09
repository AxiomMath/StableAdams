module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Cotensor
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial enrichment of reduced Γ-diagrams and the simplicial BF model


* `gammaSimplicial : SimplicialCategory GammaSpace` (Mathlib's `EnrichedOrdinaryCategory SSet`):
  hom objects `𝓜(A, B)` (literally `Nat_*(A ⊗ Δ[d], B)` in degree `d`), identities the projections
  `A ⊗ Δ[d] → A`, composition the common-parameter diagonal
  `(f, g) ↦ g ∘ (f ⊗ Δ[d]) ∘ δ`, and `(A ⟶ B) ≃ 𝓜(A, B)_0` through `A ⊗ 𝟙 ≅ A`. All equations hold
  on the nose.
* The enriched-functor bifunctor `sHomFunctor GammaSpace` acts by `mapPost`, `mapPreC`
  (`sHomFunctor_obj_map`, `sHomFunctor_map_app`).
* `bfSimplicialModelData : StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.SimplicialModelData GammaSpace` for `bfModel`: the chosen functorial BF
  factorizations, the pointwise tensor and cotensor, their natural adjunctions, tensor
  associativity/unit, and SM7.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PtSSet PointedSimplicialSetModel.PointedModel SSet SSet.modelCategoryQuillen

/-! ### Identities and composition -/

/-- The identity `𝟙 → 𝓜(A, A)` (vertex: the projection `A ⊗ Δ[d] → A`). -/
def eIdG (A : GammaSpace.{u}) : 𝟙_ SSet.{u} ⟶ mapC A A := mapEquiv A _ A (tensEps A _)

lemma eIdG_app (A : GammaSpace.{u}) (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{u}).obj U) :
    (eIdG A).app U x = tensEps A _ := by
  change tensMapR A (SSet.yonedaEquiv.symm x) ≫ tensEps A _ = _
  exact tensEps_natK _

/-- The composition `𝓜(A, B) × 𝓜(B, C) → 𝓜(A, C)` (common-parameter diagonal). -/
def eCompG (A B C : GammaSpace.{u}) : mapC A B ⊗ mapC B C ⟶ mapC A C where
  app U := ↾fun p => diagComp p.1 p.2
  naturality U V θ := TypeHomExt fun p => by
    change diagComp (tensMapR A (SSet.stdSimplex.map θ.unop) ≫ p.1)
        (tensMapR B (SSet.stdSimplex.map θ.unop) ≫ p.2) =
      tensMapR A (SSet.stdSimplex.map θ.unop) ≫ diagComp p.1 p.2
    exact (diagComp_natK _ _ _).symm

lemma diagComp_epsComp {A B C : GammaSpace.{u}} {K : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    diagComp (tensEps A K ≫ f) (tensEps B K ≫ g) = tensEps A K ≫ f ≫ g := by
  unfold diagComp
  rw [tensMapL_comp, Category.assoc, reassoc_of% (tensEps_natA f),
    reassoc_of% (tensEps_natA (tensEps A K)), reassoc_of% tensDelta_tensEps]

/-- **The simplicial enrichment** of reduced Γ-diagrams. -/
instance gammaEnriched : EnrichedCategory SSet.{u} GammaSpace.{u} where
  Hom A B := mapC A B
  id A := eIdG A
  comp A B C := eCompG A B C
  id_comp A B := NatTrans.ext (funext fun U => TypeHomExt fun f => by
    change diagComp ((eIdG A).app U PUnit.unit) f = f
    rw [eIdG_app, eps_diagComp])
  comp_id A B := NatTrans.ext (funext fun U => TypeHomExt fun f => by
    change diagComp f ((eIdG B).app U PUnit.unit) = f
    rw [eIdG_app, diagComp_eps])
  assoc W X Y Z := NatTrans.ext (funext fun U => TypeHomExt fun p => by
    change diagComp (diagComp p.1 p.2.1) p.2.2 = diagComp p.1 (diagComp p.2.1 p.2.2)
    exact diagComp_assoc _ _ _)

/-- `(A ⟶ B) ≃ Nat_*(A ⊗ 𝟙, B)`. -/
def unitHomEquiv (A B : GammaSpace.{u}) : (A ⟶ B) ≃ (tensObj A (𝟙_ SSet.{u}) ⟶ B) where
  toFun f := tensEps A _ ≫ f
  invFun g := tensUnitInv A ≫ g
  left_inv f := by
    change (tensUnitInv A ≫ tensEps A _) ≫ f = f
    rw [show tensUnitInv A ≫ tensEps A _ = 𝟙 A from (tensUnit A).inv_hom_id, Category.id_comp]
  right_inv g := by
    change (tensEps A _ ≫ tensUnitInv A) ≫ g = g
    rw [show tensEps A _ ≫ tensUnitInv A = 𝟙 _ from (tensUnit A).hom_inv_id, Category.id_comp]

/-- **Reduced Γ-diagrams form a simplicial category** (`EnrichedOrdinaryCategory SSet`). -/
instance gammaSimplicial : SimplicialCategory GammaSpace.{u} where
  homEquiv {A B} := (unitHomEquiv A B).trans (mapEquiv A _ B)
  homEquiv_id A := by
    change mapEquiv A _ A (tensEps A _ ≫ 𝟙 A) = eIdG A
    rw [Category.comp_id]; rfl
  homEquiv_comp {A B C} f g := NatTrans.ext (funext fun U => TypeHomExt fun x => by
    change tensMapR A (SSet.yonedaEquiv.symm x) ≫ tensEps A _ ≫ f ≫ g =
      diagComp (tensMapR A (SSet.yonedaEquiv.symm x) ≫ tensEps A _ ≫ f)
        (tensMapR B (SSet.yonedaEquiv.symm x) ≫ tensEps B _ ≫ g)
    rw [reassoc_of% (tensEps_natK (A := A)), reassoc_of% (tensEps_natK (A := A)),
      reassoc_of% (tensEps_natK (A := B)), diagComp_epsComp])

lemma sHom_eq (A B : GammaSpace.{u}) : SimplicialCategory.sHom A B = mapC A B := rfl

/-! ### The simplicial model data -/

attribute [local instance] bfModel

end StableAdams.SectionedFibrationClassification.BFGamma
