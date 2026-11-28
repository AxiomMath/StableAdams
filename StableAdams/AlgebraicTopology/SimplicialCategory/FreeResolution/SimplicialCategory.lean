module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SimplicialObject
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalized free resolution `R_• C` as a Mathlib simplicial category

For a small category `C` (`X : Cat`), `RC X` has the objects of `C`; its hom simplicial sets
are `R_• C(x, y) = NormalizedFreeResolution.FreeRes.homSSet X x y` (`n`-simplices: arrows `x → y` of `F^{n+1} C`,
operators `R(θ)`). Composition is degreewise composition in `F^{n+1} C`, identities are the
identity arrows; both commute with every `R(θ)` since these are functors fixing underlying
objects (`homMap_comp`, `homMap_id`). The ordinary category of `RC X` is its degree-zero part,
`RC X(x, y) = F C(x, y)` (`HomAt X 1 x y`), with `homEquiv` the vertex bijection
`SSet.unitHomEquiv`; so `RC X` is a `SimplicialCategory` (`EnrichedOrdinaryCategory SSet`).

* `eps X : RC X ⥤ ConstSC X`: the augmentation `ε : R_• C → C` (full evaluation
  `F^{n+1} C → C` in every degree), an enriched functor to `C` with its discrete (constant)
  enrichment `DegreewiseHammockInvariance.HamInv.ConstSC`.
* `nhcMap`: the coherent nerve on enriched functors (post-composition).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes


variable {X : Cat.{u, u}}

/-! ### Composition and identities of total arrows -/

lemma mk_eqToHom_comp {n : ℕ} {a a' b : Fpow n X} (h : a = a') (g : a' ⟶ b) :
    mk X (eqToHom h ≫ g) = mk X g := by
  subst h; simp

lemma mk_comp_eqToHom {n : ℕ} {a b b' : Fpow n X} (g : a ⟶ b) (h : b = b') :
    mk X (g ≫ eqToHom h) = mk X g := by
  subst h; simp

lemma mk_id_congr {n : ℕ} {a b : Fpow n X} (h : a = b) : mk X (𝟙 a) = mk X (𝟙 b) := by
  subst h; rfl

variable (X) in
/-- Composition of arrows of `F^n C` with matching underlying middle object. -/
def homComp {n : ℕ} {x y z : X} (f : HomAt X n x y) (g : HomAt X n y z) : HomAt X n x z :=
  ⟨⟨f.1.1, g.1.2.1, f.1.2.2 ≫ eqToHom (toX_injective X (f.2.2.trans g.2.1.symm)) ≫ g.1.2.2⟩,
    f.2.1, g.2.2⟩

variable (X) in
/-- The identity arrow of `ofX n x`. -/
def homId (n : ℕ) (x : X) : HomAt X n x x :=
  ⟨⟨ofX X n x, ofX X n x, 𝟙 _⟩, toX_ofX X n x, toX_ofX X n x⟩

lemma homComp_id {n : ℕ} {x y : X} (f : HomAt X n x y) : homComp X f (homId X n y) = f := by
  obtain ⟨⟨a, b, g⟩, ha, hb⟩ := f
  apply homMap_ext
  change mk X (g ≫ eqToHom _ ≫ 𝟙 _) = mk X g
  rw [Category.comp_id]
  exact mk_comp_eqToHom _ _

lemma homId_comp {n : ℕ} {x y : X} (f : HomAt X n x y) : homComp X (homId X n x) f = f := by
  obtain ⟨⟨a, b, g⟩, ha, hb⟩ := f
  apply homMap_ext
  change mk X (𝟙 _ ≫ eqToHom _ ≫ g) = mk X g
  rw [Category.id_comp]
  exact mk_eqToHom_comp _ _

lemma homComp_assoc {n : ℕ} {x y z w : X} (f : HomAt X n x y) (g : HomAt X n y z)
    (h : HomAt X n z w) : homComp X (homComp X f g) h = homComp X f (homComp X g h) := by
  obtain ⟨⟨a, b, f⟩, -, -⟩ := f
  obtain ⟨⟨c, d, g⟩, -, -⟩ := g
  obtain ⟨⟨e, k, h⟩, -, -⟩ := h
  apply homMap_ext
  change mk X ((f ≫ eqToHom _ ≫ g) ≫ eqToHom _ ≫ h) =
    mk X (f ≫ eqToHom _ ≫ (g ≫ eqToHom _ ≫ h))
  simp only [Category.assoc]

/-- Endpoint-preserving functors preserve composition. -/
lemma homMap_comp {n m : ℕ} {x y z : X} (G : Fpow n X ⟶ Fpow m X)
    (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a) (f : HomAt X n x y) (g : HomAt X n y z) :
    homMap G hG (homComp X f g) = homComp X (homMap G hG f) (homMap G hG g) := by
  obtain ⟨⟨a, b, f⟩, -, -⟩ := f
  obtain ⟨⟨c, d, g⟩, -, -⟩ := g
  apply homMap_ext
  change mk X (G.toFunctor.map (f ≫ eqToHom _ ≫ g)) =
    mk X (G.toFunctor.map f ≫ eqToHom _ ≫ G.toFunctor.map g)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map]

/-- Endpoint-preserving functors preserve identities. -/
lemma homMap_id {n m : ℕ} {x : X} (G : Fpow n X ⟶ Fpow m X)
    (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a) :
    homMap G hG (homId X n x) = homId X m x := by
  apply homMap_ext
  change mk X (G.toFunctor.map (𝟙 (ofX X n x))) = mk X (𝟙 (ofX X m x))
  refine (congrArg (mk X) (G.toFunctor.map_id (ofX X n x))).trans ?_
  exact mk_id_congr (toX_injective X ((hG _).trans ((toX_ofX X n x).trans (toX_ofX X m x).symm)))

/-! ### The simplicial category -/

variable (X) in
/-- **The objects of `R_• C`**: the objects of `C`. -/
def RC : Type u := X

/-- The ordinary category of `R_• C`: its degree-zero part `F C`. -/
instance : Category.{u} (RC X) where
  Hom x y := HomAt X 1 (show X from x) (show X from y)
  id x := homId X 1 x
  comp f g := homComp X f g
  id_comp := homId_comp
  comp_id := homComp_id
  assoc := homComp_assoc

/-- The hom simplicial set `R_• C(x, y)`. -/
abbrev rHom (x y : RC X) : SSet.{u} := homSSet X (show X from x) (show X from y)

lemma rHom_map_apply {x y : RC X} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K')
    (f : (rHom x y).obj K) : (rHom x y).map θ f =
      homMap ((resolution X).map θ) (toX_opMap_obj X _) f := rfl

/-- **`R_• C` is a simplicial category.** -/
instance : SimplicialCategory (RC X) where
  Hom x y := rHom x y
  id x :=
    { app K := TypeCat.ofHom fun _ => homId X (K.unop.len + 1) (show X from x)
      naturality K K' θ := by
        ext
        exact (homMap_id ((resolution X).map θ) (toX_opMap_obj X _)).symm }
  comp x y z :=
    { app K := TypeCat.ofHom fun w => homComp X w.1 w.2
      naturality K K' θ := by
        ext w
        exact (homMap_comp ((resolution X).map θ) (toX_opMap_obj X _) w.1 w.2).symm }
  id_comp x y := by
    ext K w
    exact homId_comp _
  comp_id x y := by
    ext K w
    exact homComp_id _
  assoc x y z t := by
    ext K w
    exact homComp_assoc _ _ _
  homEquiv {x y} := (SSet.unitHomEquiv (rHom x y)).symm
  homEquiv_id x := by
    ext K w
    exact homMap_id ((resolution X).map (SimplexCategory.const K.unop ⦋0⦌ 0).op)
      (toX_opMap_obj X _)
  homEquiv_comp f g := by
    ext K w
    exact homMap_comp ((resolution X).map (SimplexCategory.const K.unop ⦋0⦌ 0).op)
      (toX_opMap_obj X _) (show HomAt X 1 _ _ from f) (show HomAt X 1 _ _ from g)

lemma sHom_rc (x y : RC X) : SimplicialCategory.sHom x y = rHom x y := rfl

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC
