module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Maps
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.NerveHomComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.SimplexCategoryBar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The replacement gadget system and the reduction of right-cone cofinality

Fix an endofunctor `L` of `SSet.{u}` with a natural transformation `ℓ : 𝟭 ⟶ L` (in `Repl` it
is the inner-anodyne replacement of the small object argument).

* `LP L k Y = Lᵏ Y`, with endpoints `LPa` (the iterated units);
* the **replacement system** with index `GIdx × ℕ`: the objects `Lᵏ(Y_i)` for the necklaces and
  the right cones; `SO L ℓ E x y` is the over-category with all endpoint-preserving maps over `E`;
* `SP`: its full subcategory of **fibrant-type objects**: `k ≥ 1`, or a right cone with `k = 0`;
* `sN`: the necklace inclusion, weak when every object is a gadget (`sN_weak`); `γ` the inclusion
  of the small gadget category, weak by two-out-of-three (`γ_weak`);
* `dS`: the right-cone functor into `SP`; its commas are `Δ ↓ Map^R_Y(a, b)` (`dCommaEquiv`), so it
  is weak when every fibrant-type object has contractible right mapping space (`dS_weak`);
* `FE ρ hρ`: for a retraction `ρ : L E ⟶ E` of `ℓ_E`, the functor `(Y, g) ↦ (L Y, ρ ∘ L g)`; with
  the unit transformations it inverts the inclusion `SP ⊆ SO` on nerves (`incl_weak`);
* **`cofinal_of_system`**: if every object is a gadget and every fibrant-type object of positive
  level has contractible right mapping space, then `RightConeCofinal E x y` for every `E` with
  such a retraction `ρ`.
-/

/-! ### Iterated replacement (declared before `open Simplicial`, whose notation uses `|`) -/

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

section Pre

variable (L : CategoryTheory.Functor SSet.{u} SSet.{u})
  (ℓ : CategoryTheory.NatTrans (CategoryTheory.Functor.id SSet.{u}) L)

/-- `Lᵏ Y`. -/
def LP : ℕ → SSet.{u} → SSet.{u}
  | 0, Y => Y
  | k + 1, Y => L.obj (LP k Y)

/-- The iterated unit on a vertex. -/
def LPa : (k : ℕ) → {Y : SSet.{u}} → Y.obj (Opposite.op (SimplexCategory.mk 0)) →
    (LP L k Y).obj (Opposite.op (SimplexCategory.mk 0))
  | 0, _, a => a
  | k + 1, _, a => (ℓ.app (LP L k _)).app _ (LPa k a)

end Pre

/-- Fibrant-type indices: positive level, or a right cone at level `0`. -/
def fib : StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction.GIdx × ℕ → Prop
  | (_, _ + 1) => True
  | (.coneI _, 0) => True
  | (.neckI _, 0) => False

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

/-- Two-sided inverses on realizations: if `f ≫ g` and `g ≫ f` are weak, so is `f`. -/
lemma weak_of_comp_of_comp {A B : SSet.{u}} {f : A ⟶ B} {g : B ⟶ A}
    (hfg : SSetW.IsWeakEquivalence (f ≫ g)) (hgf : SSetW.IsWeakEquivalence (g ≫ f)) :
    SSetW.IsWeakEquivalence f := by
  unfold SSetW.IsWeakEquivalence at *
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hfg hgf
  exact IsWeakHomotopyEquivalence.of_comp_of_comp hfg hgf

/-! ### `Δ ↓ X` for weakly contractible `X` -/

/-- The terminal object of `Δ ↓ Δ[0]`. -/
def sxTerm : IsTerminal (⟨0, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 _)⟩ : SxO (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom (fun a => ⟨⟨SimplexCategory.const _ _ 0⟩,
      @Subsingleton.elim _ (stdSimplex_zero_subsingleton _) _ _⟩)
    (fun a m => sx_hom_ext (by ext t : 3; exact Subsingleton.elim _ _))

/-- **`N(Δ ↓ X)` is weakly contractible when `X` is.** -/
theorem sx_wcontr {X : SSet.{u}} (h : WContr X) : WContr (nerve (SxO X)) :=
  (weak_iff_of_weak_source _ ((sx_weak_iff (toPt X)).2 h)).2 (toPoint_weak_of_terminal sxTerm)

section Sys

variable (L : SSet.{u} ⥤ SSet.{u}) (ℓ : 𝟭 SSet.{u} ⟶ L)

/-- The objects of the replacement system. -/
abbrev SY (i : GIdx × ℕ) : SSet.{u} := LP L i.2 (GY.{u} i.1)

/-- Initial endpoints. -/
abbrev Sa (i : GIdx × ℕ) : (SY L i) _⦋0⦌ := LPa L ℓ i.2 (Ga.{u} i.1)

/-- Final endpoints. -/
abbrev Sb (i : GIdx × ℕ) : (SY L i) _⦋0⦌ := LPa L ℓ i.2 (Gb.{u} i.1)

/-- The endpoint hom `𝔖Y(a, b)` of an object of the system. -/
abbrev SH (i : GIdx × ℕ) : SSet.{u} :=
  EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (Sa L ℓ i) : Rig (SY L i)) (Rig.mk (Sb L ℓ i))

/-- The right mapping space `Map^R_Y(a, b)` of an object of the system. -/
abbrev SM (i : GIdx × ℕ) : SSet.{u} := MR (SY L i) (Sa L ℓ i) (Sb L ℓ i)

variable (E : SSet.{u}) (x y : E _⦋0⦌)

/-- **Objects of the replacement system over `E`.** -/
structure SO where
  /-- the index -/
  i : GIdx × ℕ
  /-- the map to `E` -/
  t : SY L i ⟶ E
  hx : t.app _ (Sa L ℓ i) = x
  hy : t.app _ (Sb L ℓ i) = y

variable {L ℓ E x y}

/-- Morphisms: all endpoint-preserving maps over `E`. -/
def SHom (A B : SO L ℓ E x y) : Type u :=
  {g : SY L A.i ⟶ SY L B.i //
    g.app _ (Sa L ℓ A.i) = Sa L ℓ B.i ∧ g.app _ (Sb L ℓ A.i) = Sb L ℓ B.i ∧ g ≫ B.t = A.t}

instance sCat : Category (SO L ℓ E x y) where
  Hom := SHom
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

lemma sHom_ext {A B : SO L ℓ E x y} {f g : A ⟶ B} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp] lemma s_id_val (A : SO L ℓ E x y) : (𝟙 A : A ⟶ A).1 = 𝟙 _ := rfl

@[simp] lemma s_comp_val {A B C : SO L ℓ E x y} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

variable (L ℓ E x y)

/-- The fibrant-type objects. -/
def SP : ObjectProperty (SO L ℓ E x y) := fun Z => fib Z.i

/-! ### The necklace inclusion -/

/-- **The necklace inclusion** `𝒩_E(x, y) ⥤ SO`. -/
def sN : NecO E x y ⥤ SO L ℓ E x y where
  obj A := ⟨(.neckI A.S, 0), A.t, A.hx, A.hy⟩
  map f := ⟨f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The inclusion of the small gadget category** at level `0`. -/
def γ : GOver E x y ⥤ SO L ℓ E x y where
  obj A := ⟨(A.i, 0), A.t, A.hx, A.hy⟩
  map f := ⟨f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma gIncl_γ : gIncl E x y ⋙ γ L ℓ E x y = sN L ℓ E x y := rfl

variable {L ℓ E x y}

/-- `sN ↓ G ⥤ 𝒩_Y(a, b)`. -/
def nFwd (G : SO L ℓ E x y) :
    CostructuredArrow (sN L ℓ E x y) G ⥤ NecO (SY L G.i) (Sa L ℓ G.i) (Sb L ℓ G.i) where
  obj P := ⟨P.left.S, P.hom.1, P.hom.2.1, P.hom.2.2.1⟩
  map f := ⟨f.left.1, f.left.2.1, f.left.2.2.1,
    congrArg Subtype.val (CostructuredArrow.w f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The necklace over `E` underlying a necklace over `Y`. -/
def nObj (G : SO L ℓ E x y) (B : NecO (SY L G.i) (Sa L ℓ G.i) (Sb L ℓ G.i)) : NecO E x y :=
  ⟨B.S, B.t ≫ G.t, by
    change G.t.app _ (B.t.app _ _) = _
    rw [B.hx, G.hx], by
    change G.t.app _ (B.t.app _ _) = _
    rw [B.hy, G.hy]⟩

/-- `𝒩_Y(a, b) ⥤ sN ↓ G`. -/
def nBwd (G : SO L ℓ E x y) :
    NecO (SY L G.i) (Sa L ℓ G.i) (Sb L ℓ G.i) ⥤ CostructuredArrow (sN L ℓ E x y) G where
  obj B := CostructuredArrow.mk (Y := nObj G B)
    (⟨B.t, B.hx, B.hy, rfl⟩ : (sN L ℓ E x y).obj (nObj G B) ⟶ G)
  map {B B'} f := CostructuredArrow.homMk ⟨f.1, f.2.1, f.2.2.1, by
      change f.1 ≫ B'.t ≫ G.t = B.t ≫ G.t
      rw [← Category.assoc, f.2.2.2]⟩ (sHom_ext f.2.2.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comma category of the necklace inclusion is equivalent to `𝒩_Y(a, b)`. -/
def nEquiv (G : SO L ℓ E x y) :
    CostructuredArrow (sN L ℓ E x y) G ≌ NecO (SY L G.i) (Sa L ℓ G.i) (Sb L ℓ G.i) :=
  CategoryTheory.Equivalence.mk (nFwd G) (nBwd G)
    (NatIso.ofComponents (fun P => CostructuredArrow.isoMk
      { hom := ⟨𝟙 _, rfl, rfl, by
          change 𝟙 _ ≫ P.hom.1 ≫ G.t = P.left.t
          rw [Category.id_comp]; exact P.hom.2.2.2⟩
        inv := ⟨𝟙 _, rfl, rfl, by
          change 𝟙 _ ≫ P.left.t = P.hom.1 ≫ G.t
          rw [Category.id_comp]; exact P.hom.2.2.2.symm⟩
        hom_inv_id := necHom_ext (Category.id_comp _)
        inv_hom_id := necHom_ext (Category.id_comp _) }
      (sHom_ext (Category.id_comp _))) (fun f => by
        apply CostructuredArrow.hom_ext
        apply necHom_ext
        change f.left.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.left.1
        rw [Category.comp_id, Category.id_comp]))
    (NatIso.ofComponents (fun B => Iso.refl _) (fun f => necHom_ext (by
      change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
      rw [Category.comp_id, Category.id_comp])))

variable (L ℓ E x y)

/-- **The necklace inclusion is weak** when every object of the system is a gadget. -/
theorem sN_weak (hG : ∀ i, WContr (SH L ℓ i)) :
    SSetW.IsWeakEquivalence (nerveMap (sN L ℓ E x y)) :=
  theoremA_co _ fun G => SignedWordHammockDiagram.ThmA.wcontr_of_equivalence (nEquiv G)
    ((necNerve_wcontr_iff _ _ _).2 (hG G.i))

/-- **The small gadget category includes weakly** (two-out-of-three with both necklace
inclusions). -/
theorem γ_weak (hG : ∀ i, WContr (SH L ℓ i)) :
    SSetW.IsWeakEquivalence (nerveMap (γ L ℓ E x y)) := by
  have h := sN_weak L ℓ E x y hG
  rw [← gIncl_γ, SignedWordHammockDiagram.ThmA.nerveMap_comp] at h
  exact SSetW.IsWeakEquivalence.of_comp_right (gadget_inclusion_weak E x y) h

/-! ### The right-cone functor into the fibrant-type objects -/

/-- **The right-cone functor** `Δ ↓ Map^R_E(x, y) ⥤ SP`. -/
def dS : SxO (MR E x y) ⥤ (SP L ℓ E x y).FullSubcategory where
  obj a := ⟨⟨(.coneI a.n, 0), hatR a.σ, hatR_r0 a.σ, hatR_r1 a.σ⟩, trivial⟩
  map {_ b} f := ObjectProperty.homMk ⟨rcF f.1.down, rcF_r0 _, rcF_r1 _,
    (hatR_map f.1.down b.σ).symm.trans (congrArg hatR f.2)⟩
  map_id _ := ObjectProperty.hom_ext _ (sHom_ext rcF_id)
  map_comp _ _ := ObjectProperty.hom_ext _ (sHom_ext (rcF_comp _ _))

lemma dS_ι : dS L ℓ E x y ⋙ (SP L ℓ E x y).ι = dE E x y ⋙ γ L ℓ E x y := rfl

variable {L ℓ E x y}

/-- An identity iso in `Δ ↓ X`. -/
def sxIdIso {X : SSet.{u}} {n : ℕ} {σ σ' : X _⦋n⦌} (h : σ = σ') :
    (⟨n, σ⟩ : SxO X) ≅ ⟨n, σ'⟩ where
  hom := ⟨⟨𝟙 _⟩, by subst h; change X.map (𝟙 _) σ = σ; rw [Functor.map_id_apply]⟩
  inv := ⟨⟨𝟙 _⟩, by subst h; change X.map (𝟙 _) σ = σ; rw [Functor.map_id_apply]⟩
  hom_inv_id := sx_hom_ext (Category.id_comp _)
  inv_hom_id := sx_hom_ext (Category.id_comp _)

section Comma

variable (Z : (SP L ℓ E x y).FullSubcategory)

/-- `dS ↓ Z ⥤ Δ ↓ Map^R_Y(a, b)`. -/
noncomputable def dFwd : CostructuredArrow (dS L ℓ E x y) Z ⥤ SxO (SM L ℓ Z.obj.i) where
  obj P := ⟨P.left.n, rmEquiv.symm ⟨P.hom.hom.1, P.hom.hom.2.1, P.hom.hom.2.2.1⟩⟩
  map {P P'} f := ⟨f.left.1, hatR_injective (by
    rw [hatR_map, hatR_symm, hatR_symm]
    exact congrArg (fun g => g.hom.1) (CostructuredArrow.w f))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma bwd_mem (τ : SxO (SM L ℓ Z.obj.i)) :
    (hatR τ.σ ≫ Z.obj.t).app _ (r0 τ.n) = x ∧ (hatR τ.σ ≫ Z.obj.t).app _ (r1 τ.n) = y := by
  constructor
  · change Z.obj.t.app _ ((hatR τ.σ).app _ (r0 τ.n)) = x
    rw [hatR_r0]; exact Z.obj.hx
  · change Z.obj.t.app _ ((hatR τ.σ).app _ (r1 τ.n)) = y
    rw [hatR_r1]; exact Z.obj.hy

/-- The simplex over `E` of a simplex over `Y`. -/
noncomputable def bwdObj (τ : SxO (SM L ℓ Z.obj.i)) : SxO (MR E x y) :=
  ⟨τ.n, rmEquiv.symm ⟨hatR τ.σ ≫ Z.obj.t, bwd_mem Z τ⟩⟩

/-- `Δ ↓ Map^R_Y(a, b) ⥤ dS ↓ Z`. -/
noncomputable def dBwd : SxO (SM L ℓ Z.obj.i) ⥤ CostructuredArrow (dS L ℓ E x y) Z where
  obj τ := CostructuredArrow.mk (Y := bwdObj Z τ)
    (ObjectProperty.homMk ⟨hatR τ.σ, hatR_r0 _, hatR_r1 _,
      (hatR_symm ⟨hatR τ.σ ≫ Z.obj.t, bwd_mem Z τ⟩).symm⟩)
  map {τ τ'} f := CostructuredArrow.homMk ⟨f.1, hatR_injective (by
      change hatR ((MR E x y).map f.1.down.op (rmEquiv.symm _)) = hatR (rmEquiv.symm _)
      rw [hatR_map, hatR_symm, hatR_symm, ← Category.assoc, ← hatR_map, f.2])⟩
    (ObjectProperty.hom_ext _ (sHom_ext (by
      change rcF f.1.down ≫ hatR τ'.σ = hatR τ.σ
      rw [← hatR_map, f.2])))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The comma category of `dS` is `Δ ↓ Map^R_Y(a, b)`.** -/
noncomputable def dCommaEquiv :
    CostructuredArrow (dS L ℓ E x y) Z ≌ SxO (SM L ℓ Z.obj.i) :=
  CategoryTheory.Equivalence.mk (dFwd Z) (dBwd Z)
    (NatIso.ofComponents (fun P => CostructuredArrow.isoMk (sxIdIso (hatR_injective (by
        change hatR P.left.σ = hatR (rmEquiv.symm ⟨hatR ((dFwd Z).obj P).σ ≫ Z.obj.t,
          bwd_mem Z ((dFwd Z).obj P)⟩)
        rw [hatR_symm]
        exact P.hom.hom.2.2.2.symm.trans (congrArg (· ≫ Z.obj.t)
          (hatR_symm ⟨P.hom.hom.1, P.hom.hom.2.1, P.hom.hom.2.2.1⟩)).symm)))
      (ObjectProperty.hom_ext _ (sHom_ext (by
        change rcF (𝟙 _) ≫ hatR (rmEquiv.symm _) = P.hom.hom.1
        rw [rcF_id, Category.id_comp, hatR_symm]))))
      (fun f => CostructuredArrow.hom_ext _ _ (sx_hom_ext (by
        change f.left.1.down ≫ 𝟙 _ = 𝟙 _ ≫ f.left.1.down
        rw [Category.comp_id, Category.id_comp]))))
    (NatIso.ofComponents (fun τ => sxIdIso (rmEquiv.symm_apply_apply τ.σ))
      (fun f => sx_hom_ext (by
        change f.1.down ≫ 𝟙 _ = 𝟙 _ ≫ f.1.down
        rw [Category.comp_id, Category.id_comp])))

end Comma

variable (L ℓ E x y)

/-- **The right-cone functor into the fibrant-type objects is weak** when every fibrant-type
object has a weakly contractible right mapping space. -/
theorem dS_weak (hM : ∀ i, fib i → WContr (SM L ℓ i)) :
    SSetW.IsWeakEquivalence (nerveMap (dS L ℓ E x y)) :=
  theoremA_co _ fun Z => SignedWordHammockDiagram.ThmA.wcontr_of_equivalence (dCommaEquiv Z)
    (sx_wcontr (hM Z.obj.i Z.property))

/-! ### The replacement functor over `E` -/

variable {L ℓ E x y}

lemma ell_nat {X X' : SSet.{u}} (f : X ⟶ X') : f ≫ ℓ.app X' = ℓ.app X ≫ L.map f :=
  ℓ.naturality f

lemma ell_app {X X' : SSet.{u}} (f : X ⟶ X') (a : X _⦋0⦌) :
    (L.map f).app _ ((ℓ.app X).app _ a) = (ℓ.app X').app _ (f.app _ a) :=
  (congrArg (fun g => g.app _ a) (ell_nat (ℓ := ℓ) f)).symm

variable (ρ : L.obj E ⟶ E) (hρ : ℓ.app E ≫ ρ = 𝟙 E)
include hρ

lemma rho_app (v : E _⦋0⦌) : ρ.app _ ((ℓ.app E).app _ v) = v :=
  congrArg (fun g => g.app _ v) hρ

/-- **`F_E (Y, g) = (L Y, ρ ∘ L g)`.** -/
def FE : SO L ℓ E x y ⥤ (SP L ℓ E x y).FullSubcategory where
  obj Z := ⟨⟨(Z.i.1, Z.i.2 + 1), L.map Z.t ≫ ρ, by
      change ρ.app _ ((L.map Z.t).app _ ((ℓ.app _).app _ (Sa L ℓ Z.i))) = x
      rw [ell_app, Z.hx, rho_app ρ hρ], by
      change ρ.app _ ((L.map Z.t).app _ ((ℓ.app _).app _ (Sb L ℓ Z.i))) = y
      rw [ell_app, Z.hy, rho_app ρ hρ]⟩, trivial⟩
  map {A B} g := ObjectProperty.homMk ⟨L.map g.1, by
      change (L.map g.1).app _ ((ℓ.app _).app _ (Sa L ℓ A.i)) = (ℓ.app _).app _ (Sa L ℓ B.i)
      rw [ell_app, g.2.1], by
      change (L.map g.1).app _ ((ℓ.app _).app _ (Sb L ℓ A.i)) = (ℓ.app _).app _ (Sb L ℓ B.i)
      rw [ell_app, g.2.2.1], by
      change L.map g.1 ≫ L.map B.t ≫ ρ = L.map A.t ≫ ρ
      rw [← Category.assoc, ← L.map_comp, g.2.2.2]⟩
  map_id _ := ObjectProperty.hom_ext _ (sHom_ext (L.map_id _))
  map_comp _ _ := ObjectProperty.hom_ext _ (sHom_ext (L.map_comp _ _))

lemma unit_over (Z : SO L ℓ E x y) : ℓ.app (SY L Z.i) ≫ L.map Z.t ≫ ρ = Z.t := by
  rw [← Category.assoc, ← ell_nat, Category.assoc, hρ, Category.comp_id]

/-- The unit `1 ⟹ j ∘ F_E`. -/
def ηE : 𝟭 (SO L ℓ E x y) ⟶ FE ρ hρ ⋙ (SP L ℓ E x y).ι where
  app Z := ⟨ℓ.app (SY L Z.i), rfl, rfl, unit_over ρ hρ Z⟩
  naturality _ _ g := sHom_ext (ell_nat g.1)

/-- The unit `1 ⟹ F_E ∘ j`. -/
def ηE' : 𝟭 (SP L ℓ E x y).FullSubcategory ⟶ (SP L ℓ E x y).ι ⋙ FE ρ hρ where
  app Z := ObjectProperty.homMk ⟨ℓ.app (SY L Z.obj.i), rfl, rfl, unit_over ρ hρ Z.obj⟩
  naturality _ _ g := ObjectProperty.hom_ext _ (sHom_ext (ell_nat g.hom.1))

/-- **The inclusion of the fibrant-type objects is weak on nerves.** -/
theorem incl_weak : SSetW.IsWeakEquivalence (nerveMap (SP L ℓ E x y).ι) := by
  have hid : ∀ (C : Type u) [SmallCategory C], SSetW.IsWeakEquivalence (nerveMap (𝟭 C)) :=
    fun C _ => SSetW.isWeakEquivalence_of_isIso (𝟙 _)
  have h1 := (nerveMap_weak_iff_of_natTrans (ηE (x := x) (y := y) ρ hρ)).1 (hid _)
  have h2 := (nerveMap_weak_iff_of_natTrans (ηE' (x := x) (y := y) ρ hρ)).1 (hid _)
  rw [SignedWordHammockDiagram.ThmA.nerveMap_comp] at h1 h2
  exact weak_of_comp_of_comp h2 h1

omit hρ in
/-- **Reduction of right-cone cofinality to the replacement system.** If every object `Lᵏ Yᵢ` is
a gadget and every positive-level object has weakly contractible right mapping space, then
`N d_E` is weak for every `E` admitting a retraction `ρ` of `ℓ_E`. -/
theorem cofinal_of_system (hG : ∀ i, WContr (SH L ℓ i))
    (hM : ∀ (i : GIdx) (k : ℕ), WContr (SM L ℓ (i, k + 1))) (ρ : L.obj E ⟶ E)
    (hρ : ℓ.app E ≫ ρ = 𝟙 E) : RightConeCofinal E x y := by
  have hM' : ∀ i, fib i → WContr (SM L ℓ i) := by
    rintro ⟨i, _ | k⟩ h
    · cases i with
      | neckI S => exact h.elim
      | coneI n => exact wcontr_rmap_rc n
    · exact hM i k
  have hsq : SSetW.IsWeakEquivalence (nerveMap (dE E x y ⋙ γ L ℓ E x y)) := by
    rw [← dS_ι, SignedWordHammockDiagram.ThmA.nerveMap_comp]
    exact (dS_weak L ℓ E x y hM').comp (incl_weak ρ hρ)
  rw [SignedWordHammockDiagram.ThmA.nerveMap_comp] at hsq
  exact SSetW.IsWeakEquivalence.of_comp_left (γ_weak L ℓ E x y hG) hsq

end Sys

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
