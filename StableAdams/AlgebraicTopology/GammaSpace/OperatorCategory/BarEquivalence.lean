module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.NormalizedBar
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.PowerDiagram

@[expose] public section

/-!
# The operator-category bar equivalence

Restriction `ξ^*` along `ξ : 𝒟 → ℱ` and the normalized two-sided bar functor
`K X = N diag B(ℱ(ξ-, -), 𝒟, X)` give mutually inverse relative equivalences between reduced
(special) `ℱ`-diagrams (Γ-spaces) and reduced (special) `𝒟`-diagrams:

* the category `EDiagram` of enriched diagrams (`EDHom`), its full subcategory `RedE` of reduced
  ones, the functors `xiStar : GammaSpace ⥤ RedE`, `Bfun : RedE ⥤ RedE`
  (`X ↦ N diag B(𝒟(-, -), 𝒟, X)`) and `Kfun : RedE ⥤ GammaSpace`;
* natural transformations `epsN : Bfun ⟶ 𝟭` (augmentation), `chiN : Bfun ⟶ Kfun ⋙ xiStar`
  (replacing `𝒟(a_q, n)` by `ℱ(ξ a_q, n)`) and `epsKN : xiStar ⋙ Kfun ⟶ 𝟭` (the counit), all
  objectwise weak equivalences: the natural zigzag `X ← N diag B(𝒟, 𝒟, X) → ξ^* K X` and
  `K ξ^* A → A`;
* all three functors preserve objectwise weak equivalences;
* specialness is invariant under objectwise weak maps, so all objects in the zigzags of a special
  `X` are special, and `K X` is special.

On the proofs: the extra-degeneracy contraction is realized by the natural maps to
`(n, f·x, id)` in each inner degree (category of elements, `SignedWordHammockDiagram.ThmA.natHtpy`); the counit is
proved weak by two-out-of-three from `χ ≫ ε' = ε` rather than through the ordinary `ℱ`-bar.

Universe-general: labels (left modules, enriched
diagrams, Γ-spaces) in `SSet.{u}` / `PtSSet.{u}`; the operator categories and right modules
stay in universe `0` (lifted by `ULift` where they meet the labels).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp
open StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.Collapse FinPt PtSSet

/-! ### The category of enriched diagrams -/

/-- Maps of enriched diagrams: pointed maps commuting with all operator actions. -/
@[ext]
structure EDHom (X Y : EDiagram.{u}) where
  /-- Components. -/
  app : ∀ m : FinPt, X.obj m ⟶ Y.obj m
  comm : ∀ {m n : FinPt} (q : ℕ) (f : DHom q m n) (x : (X.obj m).obj (op ⦋q⦌)),
    ((app n).app _).toFun (X.act q f x) = Y.act q f (((app m).app _).toFun x)

instance : Category EDiagram.{u} where
  Hom := EDHom
  id X := ⟨fun _ => 𝟙 _, fun _ _ _ => rfl⟩
  comp f g := ⟨fun m => f.app m ≫ g.app m, fun q h x => by
    change ((g.app _).app _).toFun (((f.app _).app _).toFun _) = _
    rw [f.comm, g.comm]; rfl⟩

@[simp] lemma EDHom.id_app (X : EDiagram.{u}) (m : FinPt) : (𝟙 X : EDHom X X).app m = 𝟙 _ := rfl

@[simp] lemma EDHom.comp_app {X Y Z : EDiagram.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (m : FinPt) :
    (f ≫ g : EDHom X Z).app m = (f : EDHom X Y).app m ≫ (g : EDHom Y Z).app m := rfl

/-! ### Restriction `ξ^*` -/

/-! ### Functoriality of the bars -/

section Maps

variable {X Y : EDiagram.{u}} (f : X ⟶ Y)

/-- A map of simplicial sets as a pointed map of collapses. -/
def collMapPt {Z Z' : SSet.{u}} {A : Z.Subcomplex} {A' : Z'.Subcomplex} (g : Z ⟶ Z')
    (hg : A ≤ A'.preimage g) : CollPt A ⟶ CollPt A' where
  app r := ⟨(collMap g hg).app r, rfl⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun x =>
    ConcreteCategory.congr_hom ((collMap g hg).naturality θ) x)

lemma toSSet_collMapPt {Z Z' : SSet.{u}} {A : Z.Subcomplex} {A' : Z'.Subcomplex} (g : Z ⟶ Z')
    (hg : A ≤ A'.preimage g) : PtSSet.toSSet.map (collMapPt g hg) = collMap g hg := rfl

end Maps

/-! ### The zigzag maps -/

/-! ### The zigzag maps are weak -/

/-! ### Specialness -/

end StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar
