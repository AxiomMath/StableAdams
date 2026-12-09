/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.FrameLiftTrivialization
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullback of constant sheaves as precomposition of functions

For a discrete group `G`, Mathlib's constant sheaf `G_X` is identified with `C(-, G)`
(`constantSheafIsoContG`).

* `toSheafify_constantSheafIsoContG`: on constants the identification is `constCont`, i.e. `c ↦` the constant
  function `c`;
* `homEquiv_constPullIso`: the abstract pullback iso `h^* G_Z ≅ G_{Z'}` (`constPullIso`) is adjunct
  to the unit of the constant sheaf on `Z'`;
* **`unit_constPull_contG`**: for `h : Z' ⟶ Z`, the composite `G_Z ⟶ h_* h^* G_Z ≅ h_* G_{Z'}` is precomposition with
  `h` on continuous functions (`precompSh`).

So global sections of pulled-back constant sheaves are the pulled-back continuous functions.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [DiscreteTopology G]

/-- **On constants, `G_X ≅ C(-, G)` sends `c` to the constant function `c`.** -/
lemma toSheafify_constantSheafIsoContG (X : TopCat.{0}) :
    toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of G)) ≫
      (constantSheafIsoContG X G).hom.hom = constCont X G := by
  have h1 : toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of G)) ≫
      sheafifyMap (Opens.grothendieckTopology X) (constCont X G) =
      constCont X G ≫ toSheafify (Opens.grothendieckTopology X) (contGPresheaf X G) :=
    (toSheafify_naturality _ (constCont X G)).symm
  have h2 : toSheafify (Opens.grothendieckTopology X) (contGPresheaf X G) ≫
      (sheafificationIso (contGSh X G)).inv.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom) (sheafificationIso (contGSh X G)).hom_inv_id
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (sheafificationIso (contGSh X G)).inv.hom) h1).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (constCont X G ≫ ·) h2).trans (Category.comp_id _))

/-- The pullback iso of constant sheaves is adjunct to the unit of the constant sheaf. -/
lemma homEquiv_constPullIso {Z Z' : TopCat.{0}} (h : Z' ⟶ Z) (M : AddCommGrpCat.{0}) :
    ((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{0} isTerminalTop).comp (oAdj h)).homEquiv _ _
      (constPullIso h M).hom =
    (constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).unit.app M := by
  rw [constPullIso, Iso.app_hom, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]
  rfl

/-- **The pullback of a constant sheaf is precomposition of continuous functions.** -/
theorem unit_constPull_contG {Z Z' : TopCat.{0}} (h : Z' ⟶ Z) :
    (oAdj h).unit.app ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)) ≫
      (oPush h).map ((constPullIso h (AddCommGrpCat.of G)).hom ≫ (constantSheafIsoContG Z' G).hom) =
    (constantSheafIsoContG Z G).hom ≫ precompSh h G := by
  apply ((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{0} isTerminalTop).homEquiv _ _).injective
  have key := homEquiv_constPullIso h (AddCommGrpCat.of G)
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply] at key
  have e : (oAdj h).unit.app ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of G)) ≫ (oPush h).map ((constPullIso h (AddCommGrpCat.of G)).hom ≫
        (constantSheafIsoContG Z' G).hom) =
      (oAdj h).homEquiv _ _ ((constPullIso h (AddCommGrpCat.of G)).hom ≫ (constantSheafIsoContG Z' G).hom) :=
    ((oAdj h).homEquiv_unit _ _ _).symm
  erw [e, (oAdj h).homEquiv_naturality_right,
    (constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{0} isTerminalTop).homEquiv_naturality_right, key,
    (constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{0} isTerminalTop).homEquiv_unit]
  have eZ := congrArg (fun φ => φ.app (op ⊤)) (toSheafify_constantSheafIsoContG G Z)
  have eZ' := congrArg (fun φ => φ.app (op ⊤)) (toSheafify_constantSheafIsoContG G Z')
  ext c
  have l1 := ConcreteCategory.congr_hom eZ c
  have l2 := ConcreteCategory.congr_hom eZ' c
  change ((constantSheafIsoContG Z' G).hom.hom.app (op ⊤)) (((constantSheafAdj (Opens.grothendieckTopology Z')
      AddCommGrpCat.{0} isTerminalTop).unit.app (AddCommGrpCat.of G)) c) =
    (precompSh h G).hom.app (op ⊤) ((constantSheafIsoContG Z G).hom.hom.app (op ⊤)
      (((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{0} isTerminalTop).unit.app
        (AddCommGrpCat.of G)) c))
  have l1' : (constantSheafIsoContG Z G).hom.hom.app (op ⊤) (((constantSheafAdj (Opens.grothendieckTopology Z)
      AddCommGrpCat.{0} isTerminalTop).unit.app (AddCommGrpCat.of G)) c) = (constCont Z G).app (op ⊤) c :=
    (ConcreteCategory.comp_apply _ _ c).symm.trans l1
  have l2' : (constantSheafIsoContG Z' G).hom.hom.app (op ⊤) (((constantSheafAdj (Opens.grothendieckTopology Z')
      AddCommGrpCat.{0} isTerminalTop).unit.app (AddCommGrpCat.of G)) c) = (constCont Z' G).app (op ⊤) c :=
    (ConcreteCategory.comp_apply _ _ c).symm.trans l2
  rw [l1', l2']
  rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
