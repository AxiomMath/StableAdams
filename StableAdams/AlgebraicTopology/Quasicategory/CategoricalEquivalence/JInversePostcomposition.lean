module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.SliceEnrichment
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-inverse maps induce weak maps on all functor cores

Let `f : V → W` be a map of quasicategories with inverse `g` and `J`-homotopies `fg ≃ 1`, `gf ≃ 1`.
Postcomposing the homotopies with every parameter family gives `J`-homotopies of the postcomposition
maps `V^A → W^A`; they restrict to the cores, and restricting along `Δ[1] ⊆ J` gives simplicial homotopy
inverses, so `core(V^A) → core(W^A)` is a Kan–Quillen weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace JEqv

universe u

open SSet QCat StableAdams.SectionedFibrationClassification.Core SliceEnrich CET SimpWeak

/-- One simplex of the postcomposed family. -/
noncomputable def pj (A : SSet.{u}) {V W : SSet.{u}} (H : V ⊗ J.{u} ⟶ W) {U : SimplexCategory}
    (Φ : A ⊗ stdSimplex.obj U ⟶ V) (j : J.{u}.obj (op U)) : A ⊗ stdSimplex.obj U ⟶ W :=
  lift Φ (snd _ _ ≫ SSet.yonedaEquiv.symm j) ≫ H

lemma pj_natural (A : SSet.{u}) {V W : SSet.{u}} (H : V ⊗ J.{u} ⟶ W) {U U' : SimplexCategory}
    (θ : U' ⟶ U) (Φ : A ⊗ stdSimplex.obj U ⟶ V) (j : J.{u}.obj (op U)) :
    pj A H ((A ◁ SSet.stdSimplex.map θ) ≫ Φ) (J.{u}.map θ.op j) = (A ◁ SSet.stdSimplex.map θ) ≫ pj A H Φ j := by
  unfold pj
  rw [← Category.assoc]
  congr 1

/-- **The postcomposed `J`-homotopy** `V^A × J → W^A`, `(Φ, t) ↦ H ∘ (Φ, t)`. -/
noncomputable def postJ (A : SSet.{u}) {V W : SSet.{u}} (H : V ⊗ J.{u} ⟶ W) : Fun A V ⊗ J.{u} ⟶ Fun A W where
  app U := ↾fun z => pj A H (U := U.unop) z.1 z.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z => pj_natural A H θ.unop z.1 z.2

lemma postJ_endpoint (A : SSet.{u}) {V W : SSet.{u}} (H : V ⊗ J.{u} ⟶ W) (i : Fin 2) {a : V ⟶ W}
    (h : lift (𝟙 V) (SSet.const (jVertex i)) ≫ H = a) :
    lift (𝟙 (Fun A V)) (SSet.const (jVertex i)) ≫ postJ A H = postMap A a :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    let Φ' : A ⊗ stdSimplex.obj U.unop ⟶ V := Φ
    change pj A H Φ' ((SSet.const (jVertex.{u} i) : Fun A V ⟶ J).app U Φ) = Φ' ≫ a
    unfold pj
    rw [← h, ← Category.assoc]
    congr 1)

/-- **Postcomposed `J`-homotopies** between postcomposition maps. -/
noncomputable def postJHom (A : SSet.{u}) {V W : SSet.{u}} {a b : V ⟶ W} (H : JHomotopy a b) :
    JHomotopy (postMap A a) (postMap A b) where
  H := postJ A H.H
  h₀ := postJ_endpoint A H.H 0 H.h₀
  h₁ := postJ_endpoint A H.H 1 H.h₁

lemma postMap_comp (A : SSet.{u}) {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    postMap A (a ≫ b) = postMap A a ≫ postMap A b :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ =>
    (Category.assoc (Φ : A ⊗ stdSimplex.obj U.unop ⟶ X) a b).symm)

lemma postMap_id (A X : SSet.{u}) : postMap A (𝟙 X) = 𝟙 (Fun A X) :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ =>
    Category.comp_id (Φ : A ⊗ stdSimplex.obj U.unop ⟶ X))

variable {V W : SSet.{u}} [V.Quasicategory] [W.Quasicategory] (f : V ⟶ W) (g : W ⟶ V)

/-- **Postcomposition on functor cores is a weak equivalence** (with its inverse). -/
theorem coreMap_postMap_weak (A₁ : JHomotopy (f ≫ g) (𝟙 V)) (A₂ : JHomotopy (g ≫ f) (𝟙 W)) (A : SSet.{u}) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (coreMap (postMap A f) : FCore A V ⟶ FCore A W) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (coreMap (postMap A g) : FCore A W ⟶ FCore A V) := by
  have h1 := simpHom_of_J (coreJHom (postJHom A A₁))
  have h2 := simpHom_of_J (coreJHom (postJHom A A₂))
  rw [postMap_comp, postMap_id, coreMap_comp, coreMap_id] at h1 h2
  exact simplicial_homotopy_equivalence_weak _ _ h1 h2

end JEqv

end StableAdams.SectionedFibrationClassification
