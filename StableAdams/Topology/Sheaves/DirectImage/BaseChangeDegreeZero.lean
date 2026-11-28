/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-zero classes through finite base change

For a commutative square `w : f' ≫ g = g' ≫ f` of spaces with `f`, `f'` finite-closed:

* `pullTop_mk₀`: the pullback of a degree-zero class `mk₀ a` is `mk₀ (ℤ ≅ g^* ℤ ⟶ g^* a)`;
* `topSections_pull`: its global section is the adjunction-unit pullback of the global section of `a`;
* **`anExtEquiv_pullTop_bc`**: in degree zero, transporting a pulled-back class of `f_* F` through the base-change
  morphism `bc` and then to `X'` (FA-A4 `anExtEquiv`) is the pullback along `g'` of its transport to `X`. This is
  the compatibility of the mate `bc` (FA-B `unit_bc`) with global sections.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

lemma pullTop_mk₀ {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {G : OSh Y} (a : topFree Y ⟶ G) :
    pullTop g (Ext.mk₀ a) = Ext.mk₀ ((freePullIso g).inv ≫ (oPull g).map a) := by
  rw [pullTop, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- **The global section of a pulled-back degree-zero class.** -/
lemma topSections_pull {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) (H : OSh Y) (a : topFree Y ⟶ H) :
    topSectionsEquiv Y' ((oPull g).obj H) ((freePullIso g).inv ≫ (oPull g).map a) =
      ((oPull g).obj H).1.map (topIn g).op
        (((oAdj g).unit.app H).hom.app (op ⊤) (topSectionsEquiv Y H a)) := by
  rw [freePullIso_inv_comp, topSectionsEquiv_freePullEquiv, Adjunction.homEquiv_unit]
  have hn := (oAdj g).unit.naturality a
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [← hn, topSectionsEquiv_naturality]
  rfl

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (w : f' ≫ g = g' ≫ f)

/-- **Degree-zero classes through finite base change.** -/
theorem anExtEquiv_pullTop_bc (hf : IsFiniteClosed f) (hf' : IsFiniteClosed f') (F : OSh X)
    (a : topFree Y ⟶ (oPush f).obj F) :
    anExtEquiv f' hf' ((oPull g').obj F) 0 ((pullTop g (Ext.mk₀ a)).comp (Ext.mk₀ ((bc w).app F)) (add_zero 0)) =
      pullTop g' (anExtEquiv f hf F 0 (Ext.mk₀ a)) := by
  rw [pullTop_mk₀, Ext.mk₀_comp_mk₀]
  rw [← Ext.mk₀_homEquiv₀_apply (anExtEquiv f hf F 0 (Ext.mk₀ a)), pullTop_mk₀,
    ← Ext.mk₀_homEquiv₀_apply (anExtEquiv f' hf' ((oPull g').obj F) 0 _)]
  congr 1
  apply (topSectionsEquiv X' ((oPull g').obj F)).injective
  rw [topSectionsEquiv_anExtEquiv_zero, topSections_pull, topSectionsEquiv_anExtEquiv_zero]
  have hL : topSectionsEquiv Y' ((oPush f').obj ((oPull g').obj F)) (((freePullIso g).inv ≫ (oPull g).map a) ≫
      (bc w).app F) = ((bc w).app F).hom.app (op ⊤) (topSectionsEquiv Y' _ ((freePullIso g).inv ≫ (oPull g).map a)) :=
    topSectionsEquiv_naturality _ _ _
  erw [hL, topSections_pull]
  set s := topSectionsEquiv Y ((oPush f).obj F) a
  -- the left side: through `bc` and the mate identity
  have h1 : ((bc w).app F).hom.app (op ⊤) (((oPull g).obj ((oPush f).obj F)).1.map (topIn g).op
      (((oAdj g).unit.app ((oPush f).obj F)).hom.app (op ⊤) s)) =
      ((oPush f').obj ((oPull g').obj F)).1.map (topIn g).op
        (((oPush g).map ((bc w).app F)).hom.app (op ⊤) (((oAdj g).unit.app ((oPush f).obj F)).hom.app (op ⊤) s)) :=
    NatTrans.naturality_apply ((bc w).app F).hom (topIn g).op _
  have h2 : ((oPush g).map ((bc w).app F)).hom.app (op ⊤) (((oAdj g).unit.app ((oPush f).obj F)).hom.app (op ⊤) s) =
      ((pushSq w).hom.app ((oPull g').obj F)).hom.app (op ⊤)
        (((oPush f).map ((oAdj g').unit.app F)).hom.app (op ⊤) s) :=
    (congrArg (fun φ => (ConcreteCategory.hom (φ.hom.app (op ⊤))) s) (unit_bc w F)).symm
  rw [h1]
  erw [h2, pushSq_hom_app_app]
  have h3 : ((oAdj g').unit.app F).hom.app (op ⊤) (F.1.map (topIn f).op s) =
      ((oPush g').obj ((oPull g').obj F)).1.map (topIn f).op (((oAdj g').unit.app F).hom.app
        (op ((Opens.map f).obj ⊤)) s) :=
    NatTrans.naturality_apply ((oAdj g').unit.app F).hom (topIn f).op s
  rw [h3]
  change ((oPull g').obj F).1.map _ (((oPull g').obj F).1.map _ (((oPull g').obj F).1.map _ _)) =
    ((oPull g').obj F).1.map _ (((oPull g').obj F).1.map _ _)
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
