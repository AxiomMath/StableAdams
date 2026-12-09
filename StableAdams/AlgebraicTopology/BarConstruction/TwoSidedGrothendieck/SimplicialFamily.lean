module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.NerveBarNaturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two-sided nerve–bar comparison for simplicial families of data

The comparison is natural
for a simplicial family of these data, and the further diagonal of the family consists of weak maps.

* `TSData`: the data `(W, F, G)` with `F : Wᵒᵖ ⥤ Cat`, `G : W ⥤ Cat` strict, and morphisms
  `(v, φ, ψ)`: a change of base `v : W ⥤ W'` with strict natural coefficient maps
  `φ : F ⟶ v.op ⋙ F'`, `ψ : G ⟶ v ⋙ G'`; composition `(v ⋙ v', φ ≫ v.op ◁ φ', ψ ≫ v ◁ ψ')`;
* `barFunctor`, `nerveQFunctor : TSData ⥤ SSet`, `(W, F, G) ↦ diag E(F, G)`, `N 𝒬(F, W, G)`,
  on morphisms `diag (barMap)` and `N (qMap)` (functoriality proved: `qMap_id`, `qMap_comp`);
* `chiNat : barFunctor ⟶ nerveQFunctor`, with components `χ` (naturality `chi_natural`);
* `familyChi X`: for a simplicial family `X : Δᵒᵖ ⥤ TSData`, the map of bisimplicial sets
  `X ⋙ barFunctor ⟶ X ⋙ nerveQFunctor` given in each degree by `χ` (`familyChi_app`), each
  component weak (`familyChi_app_weak`), and its further diagonal is weak
  (`familyChi_diag_weak`), by diagonal invariance; no fiber or saturation assumption.
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar

/-- The data of the two-sided comparison: a small category `W` with strict `F : Wᵒᵖ ⥤ Cat`,
`G : W ⥤ Cat`. -/
structure TSData : Type (w + 1) where
  /-- the base -/
  W : Type w
  [cat : SmallCategory W]
  /-- the contravariant coefficients -/
  F : Wᵒᵖ ⥤ Cat.{w, w}
  /-- the covariant coefficients -/
  G : W ⥤ Cat.{w, w}

attribute [instance] TSData.cat

/-- A change of base `v` with strict natural coefficient maps `φ : F ⟶ F' v^op`,
`ψ : G ⟶ G' v`. -/
@[ext]
structure TSData.Hom (D D' : TSData.{w}) where
  /-- the change of base -/
  v : D.W ⥤ D'.W
  /-- the contravariant coefficient map -/
  φ : D.F ⟶ v.op ⋙ D'.F
  /-- the covariant coefficient map -/
  ψ : D.G ⟶ v ⋙ D'.G

instance : Category TSData.{w} where
  Hom := TSData.Hom
  id D := ⟨𝟭 _, 𝟙 D.F, 𝟙 D.G⟩
  comp f g := ⟨f.v ⋙ g.v, f.φ ≫ Functor.whiskerLeft f.v.op g.φ,
    f.ψ ≫ Functor.whiskerLeft f.v g.ψ⟩
  id_comp f := by
    cases f
    refine TSData.Hom.ext rfl ?_ ?_ <;> exact heq_of_eq (by ext; simp)
  comp_id f := by
    cases f
    refine TSData.Hom.ext rfl ?_ ?_ <;> exact heq_of_eq (by ext; simp)
  assoc f g h := by
    refine TSData.Hom.ext rfl ?_ ?_ <;> exact heq_of_eq (by ext; simp)

lemma id_v (D : TSData.{w}) : (𝟙 D : TSData.Hom D D).v = 𝟭 _ := rfl
lemma comp_v {D D' D'' : TSData.{w}} (f : D ⟶ D') (g : D' ⟶ D'') :
    (f ≫ g : TSData.Hom D D'').v = f.v ⋙ g.v := rfl

/-! ### Functoriality of the change-of-base functors -/

lemma qMap_id (D : TSData.{w}) :
    qMap (𝟭 D.W) (𝟙 D.F) (𝟙 D.G) = 𝟭 (Obj D.F D.G) := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => ?_
  refine hom_hext rfl rfl _ _ HEq.rfl ?_ ?_
  · exact comp_eqToHom_heq _ _
  · exact eqToHom_comp_heq _ _

lemma qMap_comp {D D' D'' : TSData.{w}} (f : D ⟶ D') (g : D' ⟶ D'') :
    qMap (f ≫ g : TSData.Hom D D'').v (f ≫ g : TSData.Hom D D'').φ (f ≫ g : TSData.Hom D D'').ψ =
      qMap f.v f.φ f.ψ ⋙ qMap g.v g.φ g.ψ := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y u => ?_
  refine hom_hext rfl rfl _ _ HEq.rfl ?_ ?_
  · refine (comp_eqToHom_heq _ _).trans ?_
    exact (heq_map_comp_eqToHom (g.φ.app (op (f.v.obj X.w))).toFunctor _ _ _).symm
  · refine (eqToHom_comp_heq _ _).trans ?_
    exact (heq_eqToHom_map_comp (g.ψ.app (f.v.obj Y.w)).toFunctor _ _ _).symm

/-- `(W, F, G) ↦ diag E(F, G)`. -/
def barFunctor : TSData.{w} ⥤ SSet.{w} where
  obj D := StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (bar D.F D.G)
  map f := StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (barMap f.v f.φ f.ψ)
  map_id D := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map_id]
    congr 1
  map_comp f g := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map_comp]
    congr 1

/-- `(W, F, G) ↦ N 𝒬(F, W, G)`. -/
def nerveQFunctor : TSData.{w} ⥤ SSet.{w} where
  obj D := nerve (Obj D.F D.G)
  map f := nerveMap (qMap f.v f.φ f.ψ)
  map_id D := by
    change nerveMap (qMap (𝟭 D.W) (𝟙 D.F) (𝟙 D.G)) = _
    rw [qMap_id]
    rfl
  map_comp f g := by
    rw [qMap_comp]
    rfl

/-- **`χ` is a natural transformation** `diag E(-) ⟶ N 𝒬(-)` on the category of data. -/
def chiNat : barFunctor.{w} ⟶ nerveQFunctor.{w} where
  app D := chi D.F D.G
  naturality _ _ f := chi_natural f.v f.φ f.ψ

/-! ### Simplicial families -/

variable (X : SimplexCategoryᵒᵖ ⥤ TSData.{w})

/-- **The comparison for a simplicial family of data**: the map of bisimplicial sets
`k ↦ χ_{X_k} : diag E(F_k, G_k) ⟶ N 𝒬(F_k, W_k, G_k)`, natural in the simplicial operators of
the family. -/
def familyChi : X ⋙ barFunctor ⟶ X ⋙ nerveQFunctor := Functor.whiskerLeft X chiNat

lemma familyChi_app (k : SimplexCategoryᵒᵖ) :
    (familyChi X).app k = chi (X.obj k).F (X.obj k).G := rfl

/-- Each component of the family comparison is a weak equivalence. -/
theorem familyChi_app_weak (k : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence ((familyChi X).app k) :=
  chi_weak (X.obj k).F (X.obj k).G

/-- **The further diagonal of the family comparison is a weak equivalence.** -/
theorem familyChi_diag_weak :
    SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (familyChi X)) :=
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise _ (familyChi_app_weak X)

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided
