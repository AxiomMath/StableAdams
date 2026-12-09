/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Cohomology.Pullback
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.DerivedCategory.Ext.MapExactFunctorComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The composition law for pullbacks of cohomology classes

For continuous `f : X ⟶ Y`, `g : Y ⟶ Z`:

* **`pullCompIso f g : (f ≫ g)^* ≅ g^* ⋙ f^*`** (uniqueness of left adjoints of `(f ≫ g)_* = g_* ∘ f_*`);
* **`freePullOpenIso_comp`**: the isomorphisms `h^* ℤ_U ≅ ℤ_{h⁻¹U}` are compatible with it (checked on sections
  through `secEquiv`, the adjunction `homEquiv`s and `unit_leftAdjointUniq_hom_app`);
* **`extPull_comp`**: `extPull f (extPull g x) = extPull (f ≫ g) x · pullCompIso`, from `mapExactFunctor_mapExactFunctor` and `mapExactFunctor_iso`; **`extPull_comp_eq_zero_iff`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composite adjunction `g^* ⋙ f^* ⊣ (f ≫ g)_*`. -/
def compAdj : oPull g ⋙ oPull f ⊣ oPush (f ≫ g) :=
  (oAdj g).comp (oAdj f)

/-- **Pseudofunctoriality of the inverse image**: `(f ≫ g)^* ≅ g^* ⋙ f^*`. -/
def pullCompIso : oPull (f ≫ g) ≅ oPull g ⋙ oPull f :=
  (oAdj (f ≫ g)).leftAdjointUniq (compAdj f g)

lemma compAdj_unit_inv (F : OSh Z) :
    (compAdj f g).unit.app F ≫ (oPush (f ≫ g)).map ((pullCompIso f g).inv.app F) = (oAdj (f ≫ g)).unit.app F := by
  have h := (oAdj (f ≫ g)).unit_leftAdjointUniq_hom_app (compAdj f g) F
  rw [← h, Category.assoc, ← Functor.map_comp, ← NatTrans.comp_app]
  change _ ≫ (oPush (f ≫ g)).map (((pullCompIso f g).hom ≫ (pullCompIso f g).inv).app F) = _
  rw [Iso.hom_inv_id, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The composite adjunction's `homEquiv` at `α⁻¹` is the unit of `(f ≫ g)^* ⊣ (f ≫ g)_*`. -/
lemma homEquiv_homEquiv_pullCompIso_inv (U : Opens Z) :
    (oAdj g).homEquiv _ _ ((oAdj f).homEquiv _ _ ((pullCompIso f g).inv.app (freeOpen U))) =
      (oAdj (f ≫ g)).unit.app (freeOpen U) := by
  have k1 := (compAdj f g).homEquiv_unit (freeOpen U) _ ((pullCompIso f g).inv.app (freeOpen U))
  rw [compAdj_unit_inv] at k1
  rw [← k1]
  rfl

/-- **Compatibility of `freePullOpenIso` with composition.** -/
theorem freePullOpenIso_comp (U : Opens Z) :
    (freePullOpenIso f ((Opens.map g).obj U)).inv ≫ (oPull f).map (freePullOpenIso g U).inv ≫
      (pullCompIso f g).inv.app (freeOpen U) = (freePullOpenIso (f ≫ g) U).inv := by
  have eR : (freePullOpenIso (f ≫ g) U).inv = freePullOpenEquiv (f ≫ g) U _ (𝟙 _) := by
    rw [← freePullOpenIso_inv_comp, Category.comp_id]
  rw [freePullOpenIso_inv_comp, eR]
  apply (secEquiv ((Opens.map (f ≫ g)).obj U) ((oPull (f ≫ g)).obj (freeOpen U))).injective
  have s1 := secEquiv_freePullOpenEquiv f ((Opens.map g).obj U) ((oPull (f ≫ g)).obj (freeOpen U))
    ((oPull f).map (freePullOpenIso g U).inv ≫ (pullCompIso f g).inv.app (freeOpen U))
  have s2 := (oAdj f).homEquiv_naturality_left (freePullOpenIso g U).inv ((pullCompIso f g).inv.app (freeOpen U))
  have s3 := freePullOpenIso_inv_comp g U ((oPush f).obj ((oPull (f ≫ g)).obj (freeOpen U)))
    ((oAdj f).homEquiv _ _ ((pullCompIso f g).inv.app (freeOpen U)))
  have s4 := secEquiv_freePullOpenEquiv g U ((oPush f).obj ((oPull (f ≫ g)).obj (freeOpen U)))
    ((oAdj f).homEquiv _ _ ((pullCompIso f g).inv.app (freeOpen U)))
  have s5 := secEquiv_freePullOpenEquiv (f ≫ g) U ((oPull (f ≫ g)).obj (freeOpen U)) (𝟙 _)
  rw [Adjunction.homEquiv_id] at s5
  rw [homEquiv_homEquiv_pullCompIso_inv] at s4
  rw [s2, s3] at s1
  exact s1.trans (s4.trans s5.symm)

/-- **The composition law for `extPull`.** -/
theorem extPull_comp (U : Opens Z) (F : OSh Z) (n : ℕ) (x : Ext.{0} (freeOpen U) F n) :
    extPull f ((Opens.map g).obj U) ((oPull g).obj F) n (extPull g U F n x) =
      (extPull (f ≫ g) U F n x).comp (Ext.mk₀ ((pullCompIso f g).hom.app F)) (add_zero n) := by
  rw [extPull_apply, extPull_apply, extPull_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    mapExactFunctor_mapExactFunctor (oPull g) (oPull f) (freeOpen U) n F x,
    mapExactFunctor_iso (pullCompIso f g) (freeOpen U) n F x]
  rw [← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, Category.assoc, freePullOpenIso_comp, Ext.comp_assoc_of_third_deg_zero]
  rfl

/-- **Vanishing is compatible with composition**: `extPull f (extPull g x) = 0 ↔ extPull (f ≫ g) x = 0`. -/
theorem extPull_comp_eq_zero_iff (U : Opens Z) (F : OSh Z) (n : ℕ) (x : Ext.{0} (freeOpen U) F n) :
    extPull f ((Opens.map g).obj U) ((oPull g).obj F) n (extPull g U F n x) = 0 ↔
      extPull (f ≫ g) U F n x = 0 := by
  rw [extPull_comp]
  constructor
  · intro h
    have h1 := congrArg (fun y => Ext.comp y (Ext.mk₀ ((pullCompIso f g).inv.app F)) (add_zero n)) h
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.comp_mk₀_id] at h1
    exact h1.trans (by erw [Ext.zero_comp])
  · intro h
    rw [h]
    erw [Ext.zero_comp]
    rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
