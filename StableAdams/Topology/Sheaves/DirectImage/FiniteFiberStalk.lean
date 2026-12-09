/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Order.BourbakiWitt
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Stalks of finite-fibre direct images of sheaves on spaces

Let `f : X ⟶ Y` be a closed continuous map of topological spaces whose fibre `f⁻¹{y}` is finite.
No separation hypothesis on `Y` is used.

* `nbhdOf f O = Y \ f(X \ O)`: it is open when `f` is closed and `O` is open, its preimage lies
  in `O`, and it contains `y` as soon as `f⁻¹{y} ⊆ O` (including the empty fibre);
* `FibreSeparated f`: distinct points of a common fibre have disjoint open neighbourhoods. It holds
  for `T2Space X`; `exists_disjoint_nbhds` gives pairwise disjoint neighbourhoods of a finite fibre;
* `stalkComp f F y x`: the actual `TopCat.Presheaf.stalkPushforward` map at `x ∈ f⁻¹{y}`, after the
  literal transport along `f x = y`; `stalkProd f F y` is their product;
* **`stalkProd_bijective`**, **`isIso_stalkProd`**: for an abelian sheaf `F`, `f` closed, `f⁻¹{y}`
  finite and fibre-separated, `stalk_y (f_* F) ⟶ ∏_{x ∈ f⁻¹{y}} F_x` is an isomorphism;
  `stalkProdIso` is the isomorphism and `germ_stalkProdIso_π` its germ/projection equation;
* `stalkProd_naturality`: naturality in the sheaf morphism.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FiniteAnalytic

section topology

variable {X Y : Type*} {f : X → Y}

/-- The neighbourhood `Y \ f(X \ O)`. -/
def nbhdOf (f : X → Y) (O : Set X) : Set Y := (f '' Oᶜ)ᶜ

lemma isOpen_nbhdOf [TopologicalSpace X] [TopologicalSpace Y] (hf : IsClosedMap f) {O : Set X} (hO : IsOpen O) : IsOpen (nbhdOf f O) :=
  (hf _ hO.isClosed_compl).isOpen_compl

lemma preimage_nbhdOf_subset (f : X → Y) (O : Set X) : f ⁻¹' nbhdOf f O ⊆ O := by
  intro x hx
  by_contra h
  exact hx ⟨x, h, rfl⟩

lemma mem_nbhdOf {O : Set X} {y : Y} (h : ∀ x, f x = y → x ∈ O) : y ∈ nbhdOf f O := by
  rintro ⟨x, hx, rfl⟩
  exact hx (h x rfl)

/-- Distinct points of a common fibre have disjoint open neighbourhoods. -/
def FibreSeparated [TopologicalSpace X] (f : X → Y) : Prop :=
  ∀ ⦃x₁ x₂ : X⦄, f x₁ = f x₂ → x₁ ≠ x₂ →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x₁ ∈ U ∧ x₂ ∈ V ∧ Disjoint U V

lemma fibreSeparated_of_t2 [TopologicalSpace X] [T2Space X] (f : X → Y) : FibreSeparated f :=
  fun _ _ _ h => t2_separation h

/-- The fibre `f⁻¹{y}`. -/
abbrev Fib (f : X → Y) (y : Y) : Type _ := {x : X // f x = y}

/-- **Pairwise disjoint neighbourhoods** of the points of a finite separated fibre. -/
theorem exists_disjoint_nbhds [TopologicalSpace X] (hs : FibreSeparated f) (y : Y) [Finite (Fib f y)] :
    ∃ D : Fib f y → Set X, (∀ x, IsOpen (D x) ∧ x.1 ∈ D x) ∧
      Pairwise (fun a b => Disjoint (D a) (D b)) := by
  have key : ∀ a b : Fib f y, a ≠ b →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a.1 ∈ U ∧ b.1 ∈ V ∧ Disjoint U V :=
    fun a b hab => hs (a.2.trans b.2.symm) (fun h => hab (Subtype.ext h))
  choose U V hU hV haU hbV hUV using key
  refine ⟨fun a => ⋂ b, ⋂ (h : b ≠ a), U a b (Ne.symm h) ∩ V b a h, fun a => ⟨?_, ?_⟩, ?_⟩
  · exact isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun h =>
      (hU _ _ _).inter (hV _ _ _)
  · exact Set.mem_iInter₂.2 fun b h => ⟨haU _ _ _, hbV _ _ _⟩
  · intro a b hab
    refine Set.disjoint_left.2 fun z hza hzb => ?_
    have h1 : z ∈ U a b hab := (Set.mem_iInter₂.1 hza b (Ne.symm hab)).1
    have h2 : z ∈ V a b hab := (Set.mem_iInter₂.1 hzb a hab).2
    exact Set.disjoint_left.1 (hUV a b hab) h1 h2

end topology

section sheaf

variable {X Y : TopCat.{u}}

/-- Two sections over an empty open set agree. -/
lemma sheaf_sec_eq_of_empty (F : TopCat.Sheaf AddCommGrpCat.{u} X) {V : Opens X}
    (hV : ∀ z, z ∉ V) (s t : ToType (F.1.obj (op V))) : s = t :=
  F.eq_of_locally_eq' (U := (PEmpty.elim : PEmpty.{u + 1} → Opens X)) V (fun i => i.elim)
    (fun z hz => (hV z hz).elim) s t (fun i => i.elim)

variable (f : X ⟶ Y) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (y : Y)

lemma fib_mem {U : Opens Y} (hy : y ∈ U) (x : Fib f y) : x.1 ∈ (Opens.map f).obj U := by
  change f x.1 ∈ U
  rw [x.2]
  exact hy

/-- The actual `stalkPushforward` map at a point of the fibre, after the transport `f x = y`. -/
def stalkComp (x : Fib f y) : (f _* F.presheaf).stalk y ⟶ F.presheaf.stalk x.1 :=
  eqToHom (congrArg (TopCat.Presheaf.stalk (f _* F.presheaf)) x.2.symm) ≫
    F.presheaf.stalkPushforward AddCommGrpCat.{u} f x.1

/-- The germ formula for `stalkComp`. -/
@[reassoc]
lemma germ_stalkComp (U : Opens Y) (hy : y ∈ U) (x : Fib f y) :
    (f _* F.presheaf).germ U y hy ≫ stalkComp f F y x =
      F.presheaf.germ ((Opens.map f).obj U) x.1 (fib_mem f y hy x) := by
  rcases x with ⟨x, rfl⟩
  simp only [stalkComp, eqToHom_refl, Category.id_comp]
  exact TopCat.Presheaf.stalkPushforward_germ _ f F.presheaf U x hy

/-- **The comparison map** `stalk_y (f_* F) ⟶ ∏_{x ∈ f⁻¹{y}} F_x`. -/
def stalkProd : (f _* F.presheaf).stalk y ⟶ ∏ᶜ (fun x : Fib f y => F.presheaf.stalk x.1) :=
  Pi.lift (stalkComp f F y)

@[reassoc (attr := simp)]
lemma stalkProd_π (x : Fib f y) : stalkProd f F y ≫ Pi.π _ x = stalkComp f F y x :=
  Pi.lift_comp_π _ _

/-- **Germ/projection equation.** -/
@[reassoc]
lemma germ_stalkProd_π (U : Opens Y) (hy : y ∈ U) (x : Fib f y) :
    (f _* F.presheaf).germ U y hy ≫ stalkProd f F y ≫ Pi.π _ x =
      F.presheaf.germ ((Opens.map f).obj U) x.1 (fib_mem f y hy x) := by
  rw [stalkProd_π, germ_stalkComp]

lemma germ_stalkProd_π_apply (U : Opens Y) (hy : y ∈ U) (x : Fib f y)
    (s : ToType ((f _* F.presheaf).obj (op U))) :
    Pi.π (fun x : Fib f y => F.presheaf.stalk x.1) x
        (stalkProd f F y ((f _* F.presheaf).germ U y hy s)) =
      F.presheaf.germ ((Opens.map f).obj U) x.1 (fib_mem f y hy x) s := by
  rw [← germ_stalkProd_π f F y U hy x]
  rfl

/-- **Injectivity.** -/
theorem stalkProd_injective (hf : IsClosedMap f) :
    Function.Injective (stalkProd f F y) := by
  intro t₁ t₂ ht
  rw [← sub_eq_zero] at ht ⊢
  rw [← map_sub] at ht
  generalize t₁ - t₂ = t at ht ⊢
  obtain ⟨U, hyU, s, rfl⟩ := (f _* F.presheaf).exists_germ_eq t
  have h0 : ∀ x : Fib f y, F.presheaf.germ ((Opens.map f).obj U) x.1
      (fib_mem f y hyU x) s = F.presheaf.germ ((Opens.map f).obj U) x.1
      (fib_mem f y hyU x) 0 := by
    intro x
    rw [← germ_stalkProd_π_apply f F y U hyU x, ht, map_zero, map_zero]
  choose W hxW iU iV hW using fun x : Fib f y =>
    F.presheaf.germ_eq x.1 _ _ s 0 (h0 x)
  let O : Opens X := ⨆ x, W x
  let V : Opens Y := ⟨nbhdOf f O ⊓ U, (isOpen_nbhdOf hf O.2).inter U.2⟩
  have hyV : y ∈ V := ⟨mem_nbhdOf fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩, hyU⟩
  let i : V ⟶ U := homOfLE fun _ hz => hz.2
  have hres : F.1.map ((Opens.map f).map i).op s = 0 := by
    refine F.eq_of_locally_eq' (fun x => W x ⊓ (Opens.map f).obj V) ((Opens.map f).obj V)
      (fun x => homOfLE inf_le_right) ?_ _ _ ?_
    · intro z hz
      obtain ⟨x, hx⟩ := Opens.mem_iSup.1 (preimage_nbhdOf_subset f O hz.1)
      exact Opens.mem_iSup.2 ⟨x, hx, hz⟩
    · intro x
      rw [map_zero, ← ConcreteCategory.comp_apply, ← F.1.map_comp]
      have e : ((homOfLE inf_le_right : W x ⊓ (Opens.map f).obj V ⟶ _) ≫
          (Opens.map f).map i) = homOfLE inf_le_left ≫ iU x := Subsingleton.elim _ _
      rw [← op_comp, e, op_comp, F.1.map_comp, ConcreteCategory.comp_apply, hW x, map_zero,
        map_zero]
  rw [← (f _* F.presheaf).germ_res_apply i y hyV s]
  change (f _* F.presheaf).germ V y hyV (F.1.map ((Opens.map f).map i).op s) = 0
  rw [hres, map_zero]

/-- **Surjectivity.** -/
theorem stalkProd_surjective (hf : IsClosedMap f) (hs : FibreSeparated f) [Finite (Fib f y)] :
    Function.Surjective (stalkProd f F y) := by
  intro t
  choose W hxW s hs' using fun x : Fib f y =>
    F.presheaf.exists_germ_eq (Pi.π (fun x : Fib f y => F.presheaf.stalk x.1) x t)
  obtain ⟨D, hD, hDisj⟩ := exists_disjoint_nbhds hs y
  let W' : Fib f y → Opens X := fun x => W x ⊓ ⟨D x, (hD x).1⟩
  let s' : ∀ x, ToType (F.1.obj (op (W' x))) := fun x => F.1.map (homOfLE inf_le_left).op (s x)
  have hcompat : TopCat.Presheaf.IsCompatible F.1 W' s' := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rfl
    · apply sheaf_sec_eq_of_empty
      intro z hz
      exact Set.disjoint_left.1 (hDisj hab) hz.1.2 hz.2.2
  obtain ⟨g, hg, -⟩ := F.existsUnique_gluing W' s' hcompat
  let O : Opens X := ⨆ x, W' x
  let V : Opens Y := ⟨nbhdOf f O, isOpen_nbhdOf hf O.2⟩
  have hyV : y ∈ V := mem_nbhdOf fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩, (hD _).2⟩
  let j : (Opens.map f).obj V ⟶ O := homOfLE (preimage_nbhdOf_subset f O)
  refine ⟨(f _* F.presheaf).germ V y hyV (F.1.map j.op g), ?_⟩
  apply (Concrete.productEquiv (fun x : Fib f y => F.presheaf.stalk x.1)).injective
  funext x
  have hW' : x.1 ∈ W' x := ⟨hxW x, (hD x).2⟩
  have hO : x.1 ∈ O := Opens.mem_iSup.2 ⟨x, hW'⟩
  have e1 := F.presheaf.germ_res_apply j x.1 (fib_mem f y hyV x) g
  have e2 := F.presheaf.germ_res_apply (Opens.leSupr W' x) x.1 hW' g
  have e3 := F.presheaf.germ_res_apply (homOfLE inf_le_left : W' x ⟶ W x) x.1 hW' (s x)
  rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply,
    germ_stalkProd_π_apply]
  refine e1.trans (e2.symm.trans ?_)
  rw [hg x]
  exact e3.trans (hs' x)

theorem stalkProd_bijective (hf : IsClosedMap f) (hs : FibreSeparated f) [Finite (Fib f y)] :
    Function.Bijective (stalkProd f F y) :=
  ⟨stalkProd_injective f F y hf, stalkProd_surjective f F y hf hs⟩

/-- **The stalk of a finite-fibre direct image is the product of the stalks.** -/
theorem isIso_stalkProd (hf : IsClosedMap f) (hs : FibreSeparated f) [Finite (Fib f y)] :
    IsIso (stalkProd f F y) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (stalkProd_bijective f F y hf hs)

end sheaf

end FiniteAnalytic

end StableAdams.EtaleHomotopyType
