/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisConnecting
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullback of sheaf cohomology classes along continuous maps

For a continuous map `g : X ⟶ Y`, an open `U ⊆ Y` and an abelian sheaf `F` on `Y`, sheaf cohomology over `U` is
`Ext^n(ℤ_U, F)` (the `freeOpen` model). The inverse image `g^*` is exact (`oPull`).

* `freePullOpenEquiv g U F`: `(g^* ℤ_U ⟶ F) ≃ (ℤ_{g⁻¹U} ⟶ F)`, through the adjunction `g^* ⊣ g_*` and the section
  equivalences `secEquiv`; `freePullOpenEquiv_naturality`;
* **`freePullOpenIso g U : g^* ℤ_U ≅ ℤ_{g⁻¹U}`** (Yoneda), with `freePullOpenIso_inv_comp`;
* **`extPull g U F n : Ext^n(ℤ_U, F) →+ Ext^n(ℤ_{g⁻¹U}, g^* F)`**: apply the exact functor `g^*`
  (Mathlib `Ext.mapExactFunctor`) and precompose with `freePullOpenIso`;
* `freePullOpenIso_restr`: the isomorphisms are compatible with `ℤ_V ⟶ ℤ_U` for `V ≤ U`;
* **`extPull_extRes`**: `extPull` commutes with restriction to smaller opens.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X Y : TopCat.{0}} (g : X ⟶ Y)

/-- `(g^* ℤ_U ⟶ F) ≃ (ℤ_{g⁻¹U} ⟶ F)`. -/
def freePullOpenEquiv (U : Opens Y) (F : OSh X) :
    ((oPull g).obj (freeOpen U) ⟶ F) ≃ (freeOpen ((Opens.map g).obj U) ⟶ F) :=
  ((oAdj g).homEquiv _ _).trans
    ((secEquiv U ((oPush g).obj F)).toEquiv.trans (secEquiv ((Opens.map g).obj U) F).symm.toEquiv)

lemma secEquiv_freePullOpenEquiv (U : Opens Y) (F : OSh X) (a : (oPull g).obj (freeOpen U) ⟶ F) :
    secEquiv ((Opens.map g).obj U) F (freePullOpenEquiv g U F a) =
      secEquiv U ((oPush g).obj F) ((oAdj g).homEquiv _ _ a) :=
  AddEquiv.apply_symm_apply _ _

lemma freePullOpenEquiv_naturality (U : Opens Y) {F F' : OSh X} (φ : F ⟶ F')
    (a : (oPull g).obj (freeOpen U) ⟶ F) :
    freePullOpenEquiv g U F' (a ≫ φ) = freePullOpenEquiv g U F a ≫ φ := by
  apply (secEquiv ((Opens.map g).obj U) F').injective
  rw [secEquiv_freePullOpenEquiv, secEquiv_comp, secEquiv_freePullOpenEquiv,
    Adjunction.homEquiv_naturality_right, secEquiv_comp]
  rfl

/-- **`g^* ℤ_U ≅ ℤ_{g⁻¹U}`.** -/
def freePullOpenIso (U : Opens Y) : (oPull g).obj (freeOpen U) ≅ freeOpen ((Opens.map g).obj U) :=
  (Coyoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun F => (freePullOpenEquiv g U F).toIso)
      (fun {F F'} φ => by
        ext a
        exact freePullOpenEquiv_naturality g U φ a))).unop.symm

lemma freePullOpenIso_inv_comp (U : Opens Y) (F : OSh X) (a : (oPull g).obj (freeOpen U) ⟶ F) :
    (freePullOpenIso g U).inv ≫ a = freePullOpenEquiv g U F a := by
  change freePullOpenEquiv g U _ (𝟙 _) ≫ a = _
  rw [← freePullOpenEquiv_naturality, Category.id_comp]

/-- A composite of two additive maps sends `0` to `0`. The value is a variable and the additive structures are plain
implicit arguments bound before the first explicit one, so the conclusion is unified with the goal first and is
syntactically the goal. -/
private lemma eq_zero_of_hom {A B C : Type*} {iA : AddZero A} {iB : AddZero B} {iC : AddZero C} {s : C}
    (φ : A →+ B) (ψ : B →+ C) (hs : s = ψ (φ 0)) : s = 0 := by
  rw [hs, map_zero, map_zero]

/-- A composite of two additive maps is additive, with the conventions of `eq_zero_of_hom`. -/
private lemma eq_add_of_hom {A B C : Type*} {iA : AddZero A} {iB : AddZero B} {iC : AddZero C} {x y : A}
    {s t u : C} (φ : A →+ B) (ψ : B →+ C) (hs : s = ψ (φ (x + y))) (ht : t = ψ (φ x)) (hu : u = ψ (φ y)) :
    s = t + u := by
  rw [hs, ht, hu, map_add, map_add]

/-- **The pullback of a sheaf cohomology class.** -/
def extPull (U : Opens Y) (F : OSh Y) (n : ℕ) :
    Ext.{0} (freeOpen U) F n →+ Ext.{0} (freeOpen ((Opens.map g).obj U)) ((oPull g).obj F) n where
  toFun x := (Ext.mk₀ (freePullOpenIso g U).inv).comp (x.mapExactFunctor (oPull g)) (zero_add n)
  map_zero' := by
    exact eq_zero_of_hom
      (Functor.mapExtAddHom (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) (oPull g) (freeOpen U) F n)
      (Ext.precomp (Ext.mk₀ (freePullOpenIso g U).inv) ((oPull g).obj F) (zero_add n)) rfl
  map_add' x y := by
    exact eq_add_of_hom (x := x) (y := y)
      (Functor.mapExtAddHom (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) (oPull g) (freeOpen U) F n)
      (Ext.precomp (Ext.mk₀ (freePullOpenIso g U).inv) ((oPull g).obj F) (zero_add n)) rfl rfl rfl

lemma extPull_apply (U : Opens Y) (F : OSh Y) (n : ℕ) (x : Ext.{0} (freeOpen U) F n) :
    extPull g U F n x = (Ext.mk₀ (freePullOpenIso g U).inv).comp (x.mapExactFunctor (oPull g)) (zero_add n) :=
  rfl

/-- The pullback isomorphisms are compatible with the restriction maps `ℤ_V ⟶ ℤ_U`. -/
lemma freePullOpenIso_restr {V U : Opens Y} (h : V ≤ U) :
    (freePullOpenIso g V).inv ≫ (oPull g).map (freeOpenMap (homOfLE h)) =
      freeOpenMap (homOfLE ((Opens.map g).monotone h)) ≫ (freePullOpenIso g U).inv := by
  have e : (freePullOpenIso g U).inv = freePullOpenEquiv g U _ (𝟙 _) := by
    rw [← freePullOpenIso_inv_comp, Category.comp_id]
  rw [freePullOpenIso_inv_comp, e]
  apply (secEquiv ((Opens.map g).obj V) _).injective
  rw [secEquiv_freePullOpenEquiv, secEquiv_restr, secEquiv_freePullOpenEquiv,
    ← Category.comp_id ((oPull g).map (freeOpenMap (homOfLE h))),
    Adjunction.homEquiv_naturality_left, secEquiv_restr]
  rfl

/-- The diagram chase of `extPull_extRes` for an arbitrary exact functor between abelian categories. Both sides are
variables with defining equations and the `HasExt` structures are plain implicit arguments, so every instance is
read off the hypotheses. -/
private lemma extPull_extRes_aux {C D : Type*} [Category C] [Abelian C] {hC : HasExt.{0} C} [Category D]
    [Abelian D] {hD : HasExt.{0} D} (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {A' A B : C} {P' P : D} {n : ℕ} {r : A' ⟶ A} {i' : P' ⟶ G.obj A'}
    {i : P ⟶ G.obj A} {r' : P' ⟶ P} (hsq : i' ≫ G.map r = r' ≫ i) {x : Ext.{0} A B n}
    {L : Ext.{0} P' (G.obj B) n} {R : Ext.{0} P (G.obj B) n}
    (hL : L = (Ext.mk₀ i').comp (((Ext.mk₀ r).comp x (zero_add n)).mapExactFunctor G) (zero_add n))
    (hR : R = (Ext.mk₀ i).comp (x.mapExactFunctor G) (zero_add n)) :
    L = (Ext.mk₀ r').comp R (zero_add n) := by
  rw [hL, hR, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, hsq, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

/-- **`extPull` commutes with restriction.** -/
theorem extPull_extRes {V U : Opens Y} (h : V ≤ U) (F : OSh Y) {n : ℕ} (x : Ext.{0} (freeOpen U) F n) :
    extPull g V F n (extRes h x) = extRes ((Opens.map g).monotone h) (extPull g U F n x) := by
  exact extPull_extRes_aux (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (oPull g) (freePullOpenIso_restr g h)
    (extPull_apply g V F n (extRes h x)) (extPull_apply g U F n x)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
