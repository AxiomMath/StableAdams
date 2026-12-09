module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
public import StableAdams.Topology.Category.CGWH.Smash.CWComplex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Iterated smash products are collapsed `k`-products

For a finite nonempty family of pointed
spaces arranged as the leaves of a binary tree `T` (a parenthesization), the iterated topological
smash `T.eval` (built from `StableAdams.GammaSpaceHomotopyTheory.TopSmash`, `A ∧ B = k(A × B)/(A ∨ B)`) is canonically
homeomorphic to `Flat (fam T)`, the `k`-product `k(∏ᵢ Yᵢ)` collapsed along its fat wedge
`{p | ∃ i, pᵢ = yᵢ}` (`flatHomeo`), provided every leaf is compactly generated (e.g. a Hausdorff
CW complex). The canonical map sends the class of a tuple to the iterated class of its
coordinates (`flatHomeo_mk`).

The topological input is that `k`-products preserve quotient maps
(`StableAdams.ArithmeticFractureSquare.StableAdams.ArithmeticFractureSquare.CompactTest.isQuotientMap_kProdMap`), transported to the `KSpace` kification of
this library along the identity (`kSpaceKifyHomeo`, from
`StableAdams.ArithmeticFractureSquare.StableAdams.ArithmeticFractureSquare.CompactTest.generatedBy_tests_eq_compactlyGenerated`).
-/

open Topology

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash

/-! ### Kification tools -/

section KTools

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map induces a continuous map of kifications. -/
lemma continuous_kmap {f : X → Y} (hf : Continuous f) :
    Continuous (fun x : KSpace X => (show KSpace Y from f (show X from x))) := by
  refine continuous_from_compactlyGenerated (X := X) _ fun S h => ?_
  exact continuous_toKSpace_compHaus S ⟨_, hf.comp h.continuous⟩

/-- `k Z ≃ₜ k Z` between this library's `KSpace` and `StableAdams.ArithmeticFractureSquare`'s `kify` (identity). -/
def kSpaceKifyHomeo (Z : Type u) [TopologicalSpace Z] : KSpace Z ≃ₜ StableAdams.ArithmeticFractureSquare.CompactTest.kify.{u} Z where
  toEquiv := Equiv.refl _
  continuous_toFun :=
    continuous_id_of_le (le_of_eq (StableAdams.ArithmeticFractureSquare.CompactTest.generatedBy_tests_eq_compactlyGenerated.{u} Z).symm)
  continuous_invFun :=
    continuous_id_of_le (le_of_eq (StableAdams.ArithmeticFractureSquare.CompactTest.generatedBy_tests_eq_compactlyGenerated.{u} Z))

/-- **`k`-products of quotient maps of compactly generated spaces are quotient maps**, for this
library's kification. -/
theorem isQuotientMap_kProd {A₁ B₁ A₂ B₂ : Type u} [TopologicalSpace A₁] [TopologicalSpace B₁]
    [TopologicalSpace A₂] [TopologicalSpace B₂] [UCompactlyGeneratedSpace.{u} A₁]
    [UCompactlyGeneratedSpace.{u} B₁] [UCompactlyGeneratedSpace.{u} A₂]
    [UCompactlyGeneratedSpace.{u} B₂] {q₁ : A₁ → B₁} {q₂ : A₂ → B₂} (h₁ : IsQuotientMap q₁)
    (h₂ : IsQuotientMap q₂) :
    IsQuotientMap (fun p : KSpace (A₁ × A₂) =>
      (show KSpace (B₁ × B₂) from Prod.map q₁ q₂ (show A₁ × A₂ from p))) := by
  have := StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace.{u} A₁
  have := StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace.{u} B₁
  have := StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace.{u} A₂
  have := StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace.{u} B₂
  have h := StableAdams.ArithmeticFractureSquare.CompactTest.isQuotientMap_kProdMap.{u} (q₁ := ⟨q₁, h₁.continuous⟩)
    (q₂ := ⟨q₂, h₂.continuous⟩) h₁ h₂
  have h' := (kSpaceKifyHomeo (B₁ × B₂)).symm.isQuotientMap.comp
    (h.comp (kSpaceKifyHomeo (A₁ × A₂)).isQuotientMap)
  exact h'

/-- `k(kX × kY) ≃ₜ k(X × Y)` (identity on points). -/
def kProdKSpaceHomeo (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    KSpace (KSpace X × KSpace Y) ≃ₜ KSpace (X × Y) where
  toFun p := (show KSpace (X × Y) from p)
  invFun p := (show KSpace (KSpace X × KSpace Y) from p)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_toKSpace (Z := KSpace (KSpace X × KSpace Y)) (Y := X × Y)
      (fun p => (show X × Y from p)) ?_
    exact (((continuous_ofKSpace X).comp continuous_fst).prodMk
      ((continuous_ofKSpace Y).comp continuous_snd)).comp (continuous_ofKSpace _)
  continuous_invFun := by
    refine continuous_from_compactlyGenerated (X := X × Y) _ fun S g => ?_
    have h1 := continuous_toKSpace_compHaus S ⟨_, continuous_fst.comp g.continuous⟩
    have h2 := continuous_toKSpace_compHaus S ⟨_, continuous_snd.comp g.continuous⟩
    exact continuous_toKSpace_compHaus (Y := KSpace X × KSpace Y) S ⟨_, h1.prodMk h2⟩

/-- A compactly generated space is its own kification. -/
def kSpaceSelfHomeo (X : Type u) [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] :
    KSpace X ≃ₜ X where
  toFun x := (show X from x)
  invFun x := (show KSpace X from x)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_ofKSpace X
  continuous_invFun := @continuous_toKSpace X X _ _ _ id continuous_id

instance (X : Type u) [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] {r : X → X → Prop} :
    UCompactlyGeneratedSpace.{u} (Quot r) :=
  uCompactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

end KTools

/-! ### Quotients collapsing one subset -/

section Collapse

variable {α : Type*} (P : α → Prop)

/-- The relation identifying all points of `P` with each other. -/
def collapseRel (a b : α) : Prop := P a ∧ P b

/-- `[a] = [b]` in the collapse iff `a = b` or both lie in `P`. -/
lemma quot_mk_eq_iff (a b : α) :
    Quot.mk (collapseRel P) a = Quot.mk (collapseRel P) b ↔ a = b ∨ (P a ∧ P b) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel x y hxy => exact Or.inr hxy
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

end Collapse

/-- `[p] = [q]` in `A ∧ B` iff `p = q` or both lie in the wedge. -/
lemma topSmash_mk_eq_iff {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A}
    {b₀ : B} (p q : KSpace (A × B)) :
    (TopSmash.mk p : TopSmash a₀ b₀) = TopSmash.mk q ↔ p = q ∨
      (((show A × B from p).1 = a₀ ∨ (show A × B from p).2 = b₀) ∧
        ((show A × B from q).1 = a₀ ∨ (show A × B from q).2 = b₀)) :=
  quot_mk_eq_iff (fun p : KSpace (A × B) => (show A × B from p).1 = a₀ ∨
    (show A × B from p).2 = b₀) p q

/-! ### Pointed spaces, the fat wedge and its collapse -/

/-- A pointed topological space. -/
structure PSpace where
  /-- the underlying type -/
  X : Type u
  [top : TopologicalSpace X]
  /-- the basepoint -/
  pt : X

attribute [instance] PSpace.top

section Flat

variable {ι : Type*} (F : ι → PSpace.{u})

/-- The fat wedge: tuples with at least one basepoint coordinate. -/
def Fat (p : ∀ i, (F i).X) : Prop := ∃ i, p i = (F i).pt

/-- **The `k`-product collapsed along its fat wedge**: `k(∏ᵢ Yᵢ) / {p | ∃ i, pᵢ = yᵢ}`. -/
def Flat : Type _ := Quot (collapseRel (fun p : KSpace (∀ i, (F i).X) => Fat F p))

instance : TopologicalSpace (Flat F) :=
  inferInstanceAs (TopologicalSpace (Quot (collapseRel (fun p : KSpace (∀ i, (F i).X) =>
    Fat F p))))

variable {F}

/-- The class of a tuple. -/
def Flat.mk (p : KSpace (∀ i, (F i).X)) : Flat F := Quot.mk _ p

lemma Flat.continuous_mk : Continuous (Flat.mk (F := F)) := continuous_quot_mk

lemma Flat.mk_eq_iff (p q : KSpace (∀ i, (F i).X)) :
    Flat.mk p = Flat.mk q ↔ p = q ∨ (Fat F p ∧ Fat F q) :=
  quot_mk_eq_iff _ p q

variable (F) in
/-- The basepoint of the collapse: the class of the fat wedge. -/
def Flat.base : Flat F := Flat.mk (fun i => (F i).pt)

lemma Flat.mk_eq_base [Nonempty ι] {p : KSpace (∀ i, (F i).X)} (hp : Fat F p) :
    Flat.mk p = Flat.base F :=
  (Flat.mk_eq_iff _ _).2 (Or.inr ⟨hp, ⟨Classical.arbitrary ι, rfl⟩⟩)

end Flat

/-! ### Parenthesizations -/

/-- **Parenthesized families of pointed spaces**: binary trees with pointed spaces at the
leaves. -/
inductive STree : Type (u + 1)
  | leaf (P : PSpace.{u})
  | node (l r : STree)

namespace STree

/-- The base of `A ∧ B`. -/
abbrev sBase {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a₀ : A) (b₀ : B) :
    TopSmash a₀ b₀ := smashBase a₀ b₀

/-- **The parenthesized iterated topological smash.** -/
def eval : STree.{u} → PSpace.{u}
  | leaf P => P
  | node l r => ⟨TopSmash l.eval.pt r.eval.pt, sBase l.eval.pt r.eval.pt⟩

/-- The leaves (coordinates) of a parenthesization. -/
@[reducible] def Leaves : STree.{u} → Type
  | leaf _ => PUnit
  | node l r => Leaves l ⊕ Leaves r

/-- The family of pointed spaces at the leaves. -/
def fam : (T : STree.{u}) → T.Leaves → PSpace.{u}
  | leaf P, _ => P
  | node l _, Sum.inl i => fam l i
  | node _ r, Sum.inr j => fam r j

instance instNonempty : ∀ T : STree.{u}, Nonempty T.Leaves
  | leaf _ => ⟨PUnit.unit⟩
  | node l _ => have := instNonempty l; ⟨Sum.inl (Classical.arbitrary _)⟩

instance instFinite : ∀ T : STree.{u}, Finite T.Leaves
  | leaf _ => inferInstanceAs (Finite PUnit)
  | node l r => have := instFinite l; have := instFinite r; inferInstanceAs (Finite (_ ⊕ _))

/-- Tuples of leaf coordinates. -/
abbrev Tup (T : STree.{u}) : Type u := ∀ i : T.Leaves, (T.fam i).X

/-- The left coordinates of a tuple. -/
abbrev tl {l r : STree.{u}} (p : Tup (node l r)) : Tup l := fun i => p (Sum.inl i)

/-- The right coordinates of a tuple. -/
abbrev tr {l r : STree.{u}} (p : Tup (node l r)) : Tup r := fun j => p (Sum.inr j)

/-- **The canonical map** `k(∏ Yᵢ) → T.eval`: the iterated class of the coordinates. -/
def flatten : (T : STree.{u}) → Tup T → T.eval.X
  | leaf _, p => p PUnit.unit
  | node l r, p => TopSmash.mk (kPair (flatten l (tl p)) (flatten r (tr p)))

lemma flatten_node {l r : STree.{u}} (p : Tup (node l r)) :
    flatten (node l r) p = TopSmash.mk (kPair (flatten l (tl p)) (flatten r (tr p))) := rfl

lemma fat_node {l r : STree.{u}} (p : Tup (node l r)) :
    Fat (fam (node l r)) p ↔ Fat (fam l) (tl p) ∨ Fat (fam r) (tr p) := by
  constructor
  · rintro ⟨i | j, h⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨j, h⟩
  · rintro (⟨i, h⟩ | ⟨j, h⟩)
    · exact ⟨Sum.inl i, h⟩
    · exact ⟨Sum.inr j, h⟩

lemma tup_node_ext {l r : STree.{u}} {p q : Tup (node l r)} :
    p = q ↔ tl p = tl q ∧ tr p = tr q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | j
    · exact congrFun h1 i
    · exact congrFun h2 j

/-- The canonical map sends exactly the fat wedge to the basepoint. -/
theorem flatten_eq_pt_iff : ∀ (T : STree.{u}) (p : Tup T), flatten T p = T.eval.pt ↔ Fat T.fam p
  | leaf P, p => ⟨fun h => ⟨PUnit.unit, h⟩, fun ⟨⟨⟩, h⟩ => h⟩
  | node l r, p => by
    rw [fat_node, ← flatten_eq_pt_iff l, ← flatten_eq_pt_iff r]
    change TopSmash.mk _ = TopSmash.mk _ ↔ _
    rw [topSmash_mk_eq_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl (congrArg (fun x : KSpace (_ × _) => (show _ × _ from x).1) h)
      · exact h
    · intro h
      exact Or.inr ⟨h, Or.inl rfl⟩

lemma prop_aux (A B a b a' b' : Prop) :
    ((A ∨ a ∧ a') ∧ (B ∨ b ∧ b') ∨ (a ∨ b) ∧ (a' ∨ b')) ↔ (A ∧ B ∨ (a ∨ b) ∧ (a' ∨ b')) := by
  tauto

/-- The fibers of the canonical map are the classes of the fat-wedge collapse. -/
theorem flatten_eq_iff : ∀ (T : STree.{u}) (p q : Tup T),
    flatten T p = flatten T q ↔ p = q ∨ (Fat T.fam p ∧ Fat T.fam q)
  | leaf P, p, q => by
    constructor
    · intro h
      left
      funext i
      exact h
    · rintro (rfl | ⟨⟨⟨⟩, h1⟩, ⟨⟨⟩, h2⟩⟩)
      · rfl
      · exact h1.trans h2.symm
  | node l r, p, q => by
    rw [fat_node, fat_node, tup_node_ext]
    have hl := flatten_eq_iff l (tl p) (tl q)
    have hr := flatten_eq_iff r (tr p) (tr q)
    have pl := flatten_eq_pt_iff l (tl p)
    have pr := flatten_eq_pt_iff r (tr p)
    have ql := flatten_eq_pt_iff l (tl q)
    have qr := flatten_eq_pt_iff r (tr q)
    change (TopSmash.mk (kPair (flatten l (tl p)) (flatten r (tr p))) :
        TopSmash l.eval.pt r.eval.pt) = TopSmash.mk (kPair (flatten l (tl q)) (flatten r (tr q))) ↔ _
    rw [topSmash_mk_eq_iff]
    change ((flatten l (tl p), flatten r (tr p)) = (flatten l (tl q), flatten r (tr q)) ∨
      ((flatten l (tl p) = l.eval.pt ∨ flatten r (tr p) = r.eval.pt) ∧
        (flatten l (tl q) = l.eval.pt ∨ flatten r (tr q) = r.eval.pt))) ↔ _
    rw [Prod.mk.injEq, hl, hr, pl, pr, ql, qr]
    exact prop_aux _ _ _ _ _ _

/-- The canonical map is surjective. -/
theorem flatten_surjective : ∀ T : STree.{u}, Function.Surjective (flatten T)
  | leaf P => fun x => ⟨fun _ => x, rfl⟩
  | node l r => by
    intro x
    obtain ⟨y, rfl⟩ := Quot.mk_surjective x
    obtain ⟨a, ha⟩ := flatten_surjective l (show l.eval.X × r.eval.X from y).1
    obtain ⟨b, hb⟩ := flatten_surjective r (show l.eval.X × r.eval.X from y).2
    refine ⟨fun i => match i with
      | Sum.inl i => a i
      | Sum.inr j => b j, ?_⟩
    change TopSmash.mk (kPair (flatten l a) (flatten r b)) = _
    rw [ha, hb]
    rfl

/-- `∏_{l ⊔ r} ≃ₜ ∏_l × ∏_r`. -/
def tupSplit (l r : STree.{u}) : Tup (node l r) ≃ₜ Tup l × Tup r where
  toFun p := (tl p, tr p)
  invFun x := fun i => match i with
    | Sum.inl i => x.1 i
    | Sum.inr j => x.2 j
  left_inv p := by
    funext i
    rcases i with i | j <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_apply (Sum.inl i)).prodMk
    (continuous_pi fun j => continuous_apply (Sum.inr j))
  continuous_invFun := continuous_pi fun i => by
    rcases i with i | j
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd

/-- The family has compactly generated leaves. -/
def AllCG : STree.{u} → Prop
  | leaf P => UCompactlyGeneratedSpace.{u} P.X
  | node l r => AllCG l ∧ AllCG r

/-- **The canonical map is a quotient map** (all leaves compactly generated); hence the iterated
smash is compactly generated. -/
theorem isQuotientMap_flatten : ∀ (T : STree.{u}), AllCG T →
    IsQuotientMap (fun p : KSpace (Tup T) => flatten T p) ∧ UCompactlyGeneratedSpace.{u} T.eval.X
  | leaf P, h => by
    have : UCompactlyGeneratedSpace.{u} P.X := h
    let e : KSpace (Tup (leaf P)) ≃ₜ P.X :=
      { toFun := fun p => (show Tup (leaf P) from p) PUnit.unit
        invFun := fun x => (show KSpace (Tup (leaf P)) from fun _ => x)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_apply PUnit.unit).comp (continuous_ofKSpace _)
        continuous_invFun := continuous_toKSpace (Y := Tup (leaf P)) (fun x : P.X => fun _ => x)
          (continuous_pi fun _ => continuous_id) }
    have he : (fun p : KSpace (Tup (leaf P)) => flatten (leaf P) p) = e := by
      funext p
      rfl
    rw [he]
    exact ⟨e.isQuotientMap, h⟩
  | node l r, ⟨hl, hr⟩ => by
    obtain ⟨ql, cl⟩ := isQuotientMap_flatten l hl
    obtain ⟨qr, cr⟩ := isQuotientMap_flatten r hr
    let e : KSpace (Tup (node l r)) ≃ₜ KSpace (KSpace (Tup l) × KSpace (Tup r)) :=
      (kHomeo (tupSplit l r)).trans (kProdKSpaceHomeo _ _).symm
    have hK := isQuotientMap_kProd ql qr
    have h := (isQuotientMap_quot_mk (r := topWedgeRel l.eval.pt r.eval.pt)).comp
      (hK.comp e.isQuotientMap)
    have he : (fun p : KSpace (Tup (node l r)) => flatten (node l r) p) =
        (Quot.mk (topWedgeRel l.eval.pt r.eval.pt) ∘ (fun p : KSpace (KSpace (Tup l) × KSpace (Tup r)) =>
          (show KSpace (l.eval.X × r.eval.X) from Prod.map (fun p => flatten l p)
            (fun p => flatten r p) (show KSpace (Tup l) × KSpace (Tup r) from p))) ∘ e) := by
      funext p
      rfl
    rw [he]
    refine ⟨h, ?_⟩
    exact uCompactlyGeneratedSpace_of_coinduced (X := KSpace (l.eval.X × r.eval.X))
      (continuous_quot_mk (r := topWedgeRel l.eval.pt r.eval.pt)) rfl

/-- **The flattening homeomorphism** `Flat (fam T) ≃ₜ T.eval` (all leaves compactly generated):
the parenthesized iterated smash is the `k`-product collapsed along its fat wedge. -/
def flatHomeo (T : STree.{u}) (hT : AllCG T) : Flat T.fam ≃ₜ T.eval.X where
  toFun := Quot.lift (fun p : KSpace (Tup T) => flatten T p) fun p q h =>
    (flatten_eq_iff T p q).2 (Or.inr h)
  invFun x := Flat.mk (Function.surjInv (flatten_surjective T) x)
  left_inv := by
    intro x
    obtain ⟨p, rfl⟩ := Quot.mk_surjective x
    change Flat.mk (Function.surjInv (flatten_surjective T) (flatten T p)) = Flat.mk p
    rw [Flat.mk_eq_iff]
    exact (flatten_eq_iff T _ _).1 (Function.surjInv_eq (flatten_surjective T) _)
  right_inv x := Function.surjInv_eq (flatten_surjective T) x
  continuous_toFun := continuous_quot_lift _ (isQuotientMap_flatten T hT).1.continuous
  continuous_invFun := by
    rw [(isQuotientMap_flatten T hT).1.continuous_iff]
    have : (fun x => Flat.mk (F := T.fam) (Function.surjInv (flatten_surjective T) x)) ∘
        (fun p : KSpace (Tup T) => flatten T p) = Flat.mk := by
      funext p
      change Flat.mk (Function.surjInv (flatten_surjective T) (flatten T p)) = Flat.mk p
      rw [Flat.mk_eq_iff]
      exact (flatten_eq_iff T _ _).1 (Function.surjInv_eq (flatten_surjective T) _)
    rw [this]
    exact Flat.continuous_mk

/-- The flattening homeomorphism sends the class of a tuple to the iterated class of its
coordinates. -/
theorem flatHomeo_mk (T : STree.{u}) (hT : AllCG T) (p : Tup T) :
    flatHomeo T hT (Flat.mk p) = flatten T p := rfl

/-- The flattening homeomorphism is pointed. -/
theorem flatHomeo_base (T : STree.{u}) (hT : AllCG T) :
    flatHomeo T hT (Flat.base T.fam) = T.eval.pt :=
  (flatten_eq_pt_iff T _).2 ⟨Classical.arbitrary _, rfl⟩

end STree

end StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
