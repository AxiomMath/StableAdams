/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import StableAdams.Topology.Sheaves.LocalSystem.FrameLiftTrivialization
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.DirectImage.BaseChangeDegreeZero
import StableAdams.Topology.Sheaves.ConstantSheaf.PullbackPrecomposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant sheaves through finite base change, and degree-zero classes as functions

* `constPull_unit_apply`: `G_Z ⟶ h_* h^* G_Z ≅ h_* G_{Z'}` sends constants to constants;
* **`bc_restrC`**: for a commutative square `f' ≫ g = g' ≫ f`, the FA-B base change of the restriction
  `G_Y ⟶ f_* G_X` (cp-ClosedPart `restrC`) is the restriction `G_{Y'} ⟶ f'_* G_{X'}`, up to `constPullIso`;
* `funOfClass`, `classOfFun`: degree-zero classes with coefficients in a constant sheaf are continuous functions
  (`constantSheafIsoContG`);
* **`funOfClass_pullTop`**: pulling back along `h` (and `constPullIso`) is precomposition with `h`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement


/-- **Element form of `homEquiv_constPullIso`**: the unit followed by `constPullIso` sends constants to
constants. -/
lemma constPull_unit_apply {Z Z' : TopCat.{0}} (h : Z' ⟶ Z) (M : AddCommGrpCat.{0}) (c : M) :
    ((oAdj h).unit.app ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M) ≫
      (oPush h).map (constPullIso h M).hom).hom.app (op ⊤)
        ((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{0} isTerminalTop).unit.app M c) =
    (constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).unit.app M c := by
  have key := homEquiv_constPullIso h M
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at key
  exact ConcreteCategory.congr_hom key c

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (w : f' ≫ g = g' ≫ f)

/-- **The base change of the restriction of a constant sheaf is the restriction.** -/
theorem bc_restrC (M : AddCommGrpCat.{0}) :
    (constPullIso g M).inv ≫ (oPull g).map (restrC f M) ≫
      (bc w).app ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) ≫
        (oPush f').map (constPullIso g' M).hom = restrC f' M := by
  apply ((constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext c
  set uY := (constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{0} isTerminalTop).unit.app M c
  set uY' := (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop).unit.app M c
  set uX := (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0} isTerminalTop).unit.app M c
  set uX' := (constantSheafAdj (Opens.grothendieckTopology X') AddCommGrpCat.{0} isTerminalTop).unit.app M c
  -- right side
  have hR : (restrC f' M).hom.app (op ⊤) uY' = uX' := constPull_unit_apply f' M c
  -- step 1
  have hinv : ∀ x, (constPullIso g M).inv.hom.app (op ⊤) ((constPullIso g M).hom.hom.app (op ⊤) x) = x := fun x => by
    change ((constPullIso g M).hom ≫ (constPullIso g M).inv).hom.app (op ⊤) x = x
    rw [Iso.hom_inv_id]
    rfl
  have h1 : (constPullIso g M).inv.hom.app (op ⊤) uY' =
      ((oAdj g).unit.app ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).obj M)).hom.app (op ⊤) uY :=
    (congrArg (fun t => (constPullIso g M).inv.hom.app (op ⊤) t) (constPull_unit_apply g M c)).symm.trans (hinv _)
  -- step 2
  have h2 : ((oPull g).map (restrC f M)).hom.app (op ⊤)
      (((oAdj g).unit.app ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).obj M)).hom.app (op ⊤) uY) =
      ((oAdj g).unit.app ((oPush f).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).hom.app
        (op ⊤) ((restrC f M).hom.app (op ⊤) uY) := by
    have := (oAdj g).unit.naturality (restrC f M)
    exact (congrArg (fun φ => (ConcreteCategory.hom (φ.hom.app (op ⊤))) uY) this).symm
  have h3 : (restrC f M).hom.app (op ⊤) uY = uX := constPull_unit_apply f M c
  -- step 4: the mate identity
  have h4 : ((bc w).app ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).hom.app (op ⊤)
      (((oAdj g).unit.app ((oPush f).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).hom.app
        (op ⊤) uX) =
      ((pushSq w).hom.app ((oPull g').obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).hom.app
        (op ⊤) (((oPush f).map ((oAdj g').unit.app
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).hom.app (op ⊤) uX) :=
    (congrArg (fun φ => (ConcreteCategory.hom (φ.hom.app (op ⊤))) uX) (unit_bc w
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).symm
  -- step 5
  have h5 : ((oAdj g').unit.app ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) ≫
      (oPush g').map (constPullIso g' M).hom).hom.app (op ⊤) uX = uX' := constPull_unit_apply g' M c
  change (ConcreteCategory.hom (((oPush f').map (constPullIso g' M).hom).hom.app (op ⊤)))
      ((ConcreteCategory.hom (((bc w).app _).hom.app (op ⊤)))
        ((ConcreteCategory.hom (((oPull g).map (restrC f M)).hom.app (op ⊤)))
          ((ConcreteCategory.hom ((constPullIso g M).inv.hom.app (op ⊤))) uY'))) = (restrC f' M).hom.app (op ⊤) uY'
  rw [hR, h1, h2, h3, h4, pushSq_hom_app_app]
  have hn := NatTrans.naturality_apply (constPullIso g' M).hom.hom ((eSq w).inv.app ⊤).op
    (((oPush f).map ((oAdj g').unit.app
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).hom.app (op ⊤) uX)
  erw [hn]
  have h5' : (constPullIso g' M).hom.hom.app (op ((Opens.map g').obj ((Opens.map f).obj ⊤)))
      (((oPush f).map ((oAdj g').unit.app
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).hom.app (op ⊤) uX) = uX' := h5
  erw [h5']
  have he : ((eSq w).inv.app (⊤ : Opens Y)) = 𝟙 (⊤ : Opens X') := Subsingleton.elim _ _
  erw [he, op_id, CategoryTheory.Functor.map_id]
  rfl

section funs

variable (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [DiscreteTopology G]

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [DiscreteTopology G] in
lemma homEquiv₀_mk₀' {Z : TopCat.{0}} {F : OSh Z} (a : topFree Z ⟶ F) : Ext.homEquiv₀ (Ext.mk₀ a) = a :=
  Ext.homEquiv₀.apply_symm_apply a

/-- The continuous function of a degree-zero class with constant coefficients. -/
def funOfClass (Z : TopCat.{0})
    (x : Ext.{0} (topFree Z) ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of G)) 0) : C(((⊤ : Opens Z)), G) :=
  (constantSheafIsoContG Z G).hom.hom.app (op ⊤) (topSectionsEquiv Z _ (Ext.homEquiv₀ x))

/-- The degree-zero class of a continuous function. -/
def classOfFun (Z : TopCat.{0}) (φ : C(((⊤ : Opens Z)), G)) :
    Ext.{0} (topFree Z) ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)) 0 :=
  Ext.mk₀ ((topSectionsEquiv Z _).symm ((constantSheafIsoContG Z G).inv.hom.app (op ⊤)
    (show ToType ((contGSh Z G).obj.obj (op ⊤)) from φ)))

lemma funOfClass_classOfFun (Z : TopCat.{0}) (φ : C(((⊤ : Opens Z)), G)) :
    funOfClass G Z (classOfFun G Z φ) = φ := by
  unfold funOfClass classOfFun
  rw [homEquiv₀_mk₀', AddEquiv.apply_symm_apply]
  change ((constantSheafIsoContG Z G).inv ≫ (constantSheafIsoContG Z G).hom).hom.app (op ⊤) _ = _
  rw [Iso.inv_hom_id]
  rfl

lemma funOfClass_injective (Z : TopCat.{0}) : Function.Injective (funOfClass G Z) := by
  intro x y h
  have hb : Function.Bijective ((constantSheafIsoContG Z G).hom.hom.app (op ⊤)) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact inferInstance
  have := (topSectionsEquiv Z _).injective (hb.1 h)
  exact Ext.homEquiv₀.injective this

/-- **Pullback of constant-coefficient classes is precomposition.** -/
theorem funOfClass_pullTop {Z Z' : TopCat.{0}} (h : Z' ⟶ Z)
    (x : Ext.{0} (topFree Z) ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of G)) 0) :
    funOfClass G Z' ((pullTop h x).comp (Ext.mk₀ (constPullIso h (AddCommGrpCat.of G)).hom) (add_zero 0)) =
      (show C(((⊤ : Opens Z')), G) from (precompSh h G).hom.app (op ⊤) (funOfClass G Z x)) := by
  obtain ⟨a, rfl⟩ := Ext.mk₀_bijective _ _ |>.2 x
  rw [pullTop_mk₀, Ext.mk₀_comp_mk₀]
  unfold funOfClass
  rw [homEquiv₀_mk₀', homEquiv₀_mk₀', topSectionsEquiv_naturality, topSections_pull]
  set s := topSectionsEquiv Z _ a
  have hn := NatTrans.naturality_apply (constPullIso h (AddCommGrpCat.of G)).hom.hom (topIn h).op
    (((oAdj h).unit.app ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of G))).hom.app (op ⊤) s)
  erw [hn]
  have hn2 := NatTrans.naturality_apply (constantSheafIsoContG Z' G).hom.hom (topIn h).op
    ((constPullIso h (AddCommGrpCat.of G)).hom.hom.app _ (((oAdj h).unit.app ((constantSheaf
      (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))).hom.app (op ⊤) s))
  erw [hn2]
  have hu := congrArg (fun φ => (ConcreteCategory.hom (φ.hom.app (op ⊤))) s) (unit_constPull_contG G h)
  erw [hu]
  ext ⟨z, hz⟩
  rfl

end funs

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
