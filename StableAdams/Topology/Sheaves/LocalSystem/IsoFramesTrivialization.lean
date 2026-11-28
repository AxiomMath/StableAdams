/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.InverseImageStalk
public import StableAdams.Topology.Sheaves.LocalSystem.IsoFrames
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sheaf `C(-, G)` and stalks of adjuncts

* `contGSh X G`: the sheaf of continuous `G`-valued functions on `X`, as an abelian sheaf;
* `uStalkTop_homEquiv_symm`: for any adjunct `ψ = (g^* ⊣ g_*)⁻¹ φ`, the stalk of `ψ` after `uStalkTop` is the
  stalk of `φ` followed by `stalkPushforward`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- `C(-, G)` as an abelian sheaf. -/
def contGSh (X : TopCat.{0}) (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] : OSh X :=
  ⟨contGPresheaf X G, contGPresheaf_isSheaf X G⟩

/-- **Stalks of an adjunct.** -/
lemma uStalkTop_homEquiv_symm {X Y : TopCat.{0}} (g : X ⟶ Y) (A : OSh Y) (B : OSh X)
    (φ : A ⟶ (oPush g).obj B) (x : X) :
    uStalkTop g A x ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        (((oAdj g).homEquiv _ _).symm φ).hom =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (g x)).map φ.hom ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} g B.obj x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV => ?_
  have h1 := germ_uStalkTop g A x V hV
  have h2 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map g).obj V) x hV (((oAdj g).homEquiv _ _).symm φ).hom
  have h3 := TopCat.Presheaf.stalkFunctor_map_germ V (g x) hV φ.hom
  have h4 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} g B.obj V x hV
  have hR : TopCat.Presheaf.germ A.obj V (g x) hV ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (g x)).map φ.hom ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} g B.obj x =
      φ.hom.app (op V) ≫ TopCat.Presheaf.germ B.obj ((Opens.map g).obj V) x hV :=
    ((reassoc_of% h3) (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} g B.obj x)).trans
      (congrArg (φ.hom.app (op V) ≫ ·) h4)
  have e : φ = (oAdj g).unit.app A ≫ (oPush g).map (((oAdj g).homEquiv _ _).symm φ) := by
    have := (oAdj g).homEquiv_unit A B (((oAdj g).homEquiv A B).symm φ)
    rw [Equiv.apply_symm_apply] at this
    exact this
  refine ((reassoc_of% h1) _).trans ((congrArg (((oAdj g).unit.app A).hom.app (op V) ≫ ·) h2).trans
    (Eq.trans ?_ hR.symm))
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun t => t.hom.app (op V) ≫ TopCat.Presheaf.germ B.obj ((Opens.map g).obj V) x hV) e).symm

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
