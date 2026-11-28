module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Gadget
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.NerveHomComparison
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.ListShape
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The small gadget category and `gadget_inclusion_weak`

The gadget category is the **small full
subcategory of endpoint-marked simplicial sets** (in universe `u`) on the necklaces `neck S`
(`S : NShape`) and the right cones `RC n` (`n : ℕ`). This is a full endpoint-marked category
containing all necklaces with `𝔖Y(a, b) ≃ *` for every object (`gadget_contr`), so it is an
instance of the hypotheses of the contractible-gadget nerve comparison.

* `GIdx`, `GY`, `Ga`, `Gb`: the object index `NShape ⊕ ℕ`, the simplicial sets and the endpoints;
* `GOver K x y`: **`(𝒢 ↓ K)_{x,y}`**, objects `t : Y_i → K` with `t a = x`, `t b = y`; morphisms
  all endpoint-preserving maps `Y_i → Y_j` over `K` (fullness), a small category in `Type u`;
* `gIncl : 𝒩_K(x, y) ⥤ (𝒢 ↓ K)_{x,y}`, the actual necklace inclusion;
* `coEquiv`: the comma category `gIncl ↓ (Y, h)` is equivalent to `𝒩_Y(a, b)`;
* **`gadget_inclusion_weak`**: `N 𝒩_K(x, y) → N (𝒢 ↓ K)_{x,y}` is a weak equivalence, for every
  `K`, `x`, `y` (no hypothesis on `K`).
-/

/-! ### The gadget objects

They are declared before `open Simplicial`, whose scoped realization notation uses `|`. -/

namespace StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

universe u

/-- The index type of gadget objects: necklace shapes and right-cone degrees. -/
inductive GIdx : Type
  | neckI : StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory.NShape → GIdx
  | coneI : ℕ → GIdx

/-- The simplicial set of a gadget object. -/
def GY : GIdx → SSet.{u}
  | .neckI S => StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory.neck.{u} S
  | .coneI n => StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone.RC.{u} n

/-- The initial endpoint. -/
def Ga : (i : GIdx) → (GY.{u} i).obj (Opposite.op (SimplexCategory.mk 0))
  | .neckI S => StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory.nα S
  | .coneI n => StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone.r0 n

/-- The final endpoint. -/
def Gb : (i : GIdx) → (GY.{u} i).obj (Opposite.op (SimplexCategory.mk 0))
  | .neckI S => StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory.nω S
  | .coneI n => StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone.r1 n

end StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA (WContr)

/-- The endpoint hom of a gadget object. -/
abbrev GH (i : GIdx) : SSet.{u} :=
  EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (Ga i) : Rig (GY.{u} i)) (Rig.mk (Gb i))

/-- **Every object of the gadget category is a gadget**: `𝔖Y(a, b)` is weakly contractible. -/
theorem gadget_contr (i : GIdx) : WContr (GH.{u} i) := by
  cases i
  exacts [neck_gadget _, rc_gadget _]

/-! ### The gadget category over `K` -/

variable (K : SSet.{u}) (x y : K _⦋0⦌)

/-- **Objects of `(𝒢 ↓ K)_{x,y}`.** -/
structure GOver where
  /-- the gadget object -/
  i : GIdx
  /-- the map to `K` -/
  t : GY.{u} i ⟶ K
  hx : t.app _ (Ga i) = x
  hy : t.app _ (Gb i) = y

variable {K x y}

/-- Morphisms: all endpoint-preserving maps over `K`. -/
def GHom (A B : GOver K x y) : Type u :=
  {g : GY.{u} A.i ⟶ GY.{u} B.i //
    g.app _ (Ga A.i) = Ga B.i ∧ g.app _ (Gb A.i) = Gb B.i ∧ g ≫ B.t = A.t}

/-- **The gadget category `(𝒢 ↓ K)_{x,y}`.** -/
instance gCat : Category (GOver K x y) where
  Hom := GHom
  id A := ⟨𝟙 _, rfl, rfl, Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1, by
      change g.1.app _ (f.1.app _ _) = _
      rw [f.2.1, g.2.1], by
      change g.1.app _ (f.1.app _ _) = _
      rw [f.2.2.1, g.2.2.1], by
      rw [Category.assoc, g.2.2.2, f.2.2.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

lemma gHom_ext {A B : GOver K x y} {f g : A ⟶ B} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp] lemma g_id_val (A : GOver K x y) : (𝟙 A : A ⟶ A).1 = 𝟙 _ := rfl

@[simp] lemma g_comp_val {A B C : GOver K x y} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

variable (K x y)

/-- **The necklace inclusion** `𝒩_K(x, y) ⥤ (𝒢 ↓ K)_{x,y}`. -/
def gIncl : NecO K x y ⥤ GOver K x y where
  obj A := ⟨.neckI A.S, A.t, A.hx, A.hy⟩
  map f := ⟨f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {K x y}

/-! ### The comma categories of the inclusion -/

/-- `gIncl ↓ G ⥤ 𝒩_Y(a, b)`: keep the factorization map. -/
def coFwd (G : GOver K x y) :
    CostructuredArrow (gIncl K x y) G ⥤ NecO (GY.{u} G.i) (Ga G.i) (Gb G.i) where
  obj P := ⟨P.left.S, P.hom.1, P.hom.2.1, P.hom.2.2.1⟩
  map f := ⟨f.left.1, f.left.2.1, f.left.2.2.1,
    congrArg Subtype.val (CostructuredArrow.w f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The necklace over `K` underlying a necklace over `Y`. -/
def coObj (G : GOver K x y) (B : NecO (GY.{u} G.i) (Ga G.i) (Gb G.i)) : NecO K x y :=
  ⟨B.S, B.t ≫ G.t, by
    change G.t.app _ (B.t.app _ _) = _
    rw [B.hx, G.hx], by
    change G.t.app _ (B.t.app _ _) = _
    rw [B.hy, G.hy]⟩

/-- `𝒩_Y(a, b) ⥤ gIncl ↓ G`. -/
def coBwd (G : GOver K x y) :
    NecO (GY.{u} G.i) (Ga G.i) (Gb G.i) ⥤ CostructuredArrow (gIncl K x y) G where
  obj B := CostructuredArrow.mk (Y := coObj G B)
    (⟨B.t, B.hx, B.hy, rfl⟩ : (gIncl K x y).obj (coObj G B) ⟶ G)
  map {B B'} f := CostructuredArrow.homMk ⟨f.1, f.2.1, f.2.2.1, by
      change f.1 ≫ B'.t ≫ G.t = B.t ≫ G.t
      rw [← Category.assoc, f.2.2.2]⟩ (gHom_ext f.2.2.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison iso on objects of the comma category. -/
def coUnitIso (G : GOver K x y) (P : CostructuredArrow (gIncl K x y) G) :
    P ≅ (coBwd G).obj ((coFwd G).obj P) :=
  CostructuredArrow.isoMk
    { hom := ⟨𝟙 _, rfl, rfl, by
        change 𝟙 _ ≫ P.hom.1 ≫ G.t = P.left.t
        rw [Category.id_comp]; exact P.hom.2.2.2⟩
      inv := ⟨𝟙 _, rfl, rfl, by
        change 𝟙 _ ≫ P.left.t = P.hom.1 ≫ G.t
        rw [Category.id_comp]; exact P.hom.2.2.2.symm⟩
      hom_inv_id := necHom_ext (Category.id_comp _)
      inv_hom_id := necHom_ext (Category.id_comp _) }
    (gHom_ext (Category.id_comp _))

/-- **The comma category `gIncl ↓ (Y, h)` is equivalent to `𝒩_Y(a, b)`.** -/
def coEquiv (G : GOver K x y) :
    CostructuredArrow (gIncl K x y) G ≌ NecO (GY.{u} G.i) (Ga G.i) (Gb G.i) where
  functor := coFwd G
  inverse := coBwd G
  unitIso := NatIso.ofComponents (coUnitIso G) (fun f => by
    apply CostructuredArrow.hom_ext
    apply necHom_ext
    change f.left.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.left.1
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun B => Iso.refl _) (fun f => necHom_ext (by
    change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
    rw [Category.comp_id, Category.id_comp]))
  functor_unitIso_comp P := necHom_ext (Category.id_comp _)

/-- The comma nerves of the necklace inclusion are weakly contractible. -/
theorem wcontr_co (G : GOver K x y) :
    WContr (nerve (CostructuredArrow (gIncl K x y) G)) :=
  SignedWordHammockDiagram.ThmA.wcontr_of_equivalence (coEquiv G)
    ((necNerve_wcontr_iff (GY.{u} G.i) (Ga G.i) (Gb G.i)).2 (gadget_contr G.i))

variable (K x y)

/-- **`gadget_inclusion_weak`**: the necklace inclusion `N 𝒩_K(x, y) → N (𝒢 ↓ K)_{x,y}` is a weak
equivalence. -/
theorem gadget_inclusion_weak : SSetW.IsWeakEquivalence (nerveMap (gIncl K x y)) :=
  theoremA_co _ wcontr_co

end StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction
