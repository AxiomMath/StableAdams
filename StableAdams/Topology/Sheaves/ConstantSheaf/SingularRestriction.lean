/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ConstantSheaf.ComplexPointsComparisonPullback
public import StableAdams.Topology.Sheaves.ExtensionByZero.VanishingOnClosed
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular restriction of a constant-coefficient class is its sheaf restriction

The comparison `affPtConstExtEquivSucc` (`Ext^{n+1}(ℤ_U, k) ≃ H^{n+1}(Sing U)`) is natural along continuous maps `g` of
point spaces through `cTransfer`, which uses the cocycle pullback `cPull : g^* k ⟶ k`. The
restriction sequence uses instead the abstract iso `constPullIso`, the uniqueness of left adjoints. These agree:
**`cPull_eq`**. The proof compares adjuncts on global sections, where both send `c ∈ k` to the constant
`0`-cochain (`toSheafify_constantSheafIsoZ0`, `homEquiv_cPull`).

Consequences:
* **`isIso_cPull`**;
* **`cTransfer_eq_resZ`**: the transfer is `resZ`, up to `ℤ_{g⁻¹U} ≅ g^* ℤ_U`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section gen

variable (k : Type) [Field k] {X : TopCat.{0}} (hX : OpensParaNormal X)
  (hpath : ∀ (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
    ∀ y ∈ N, JoinedIn (N : Set X) x y)

/-- On constants, the isomorphism `k ≅ zSheaf0` is `constZ`. -/
lemma toSheafify_constantSheafIsoZ0 :
    toSheafify (Opens.grothendieckTopology X) _ ≫ (constantSheafIsoZ0 k hX hpath).hom.hom = constZ k hX := by
  change toSheafify _ _ ≫ (sheafifyMap _ (constZ k hX) ≫ (isoSheafify _ (zSheaf0 k hX).2).inv) = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc, ← isoSheafify_hom _ (zSheaf0 k hX).2,
    Iso.hom_inv_id, Category.comp_id]

end gen

variable (k : Type) [Field k] {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (g : TopCat.of (AffPt B) ⟶ TopCat.of (AffPt A))

/-- The adjunct of `cPull`, followed into `g_* Q⁰`, is the cochain pullback. -/
lemma homEquiv_cPull :
    (oAdj g).homEquiv _ _ (cPull k g) ≫ (oPush g).map ((constantSheafIsoZ0_affPt (A := B) k).hom ≫
      kIncl k (paraNormal_affPt (A := B))) =
    (constantSheafIsoZ0_affPt (A := A) k).hom ≫ kIncl k (paraNormal_affPt (A := A)) ≫
      qSheafPull g k paraNormal_affPt paraNormal_affPt 0 := by
  rw [← Adjunction.homEquiv_naturality_right, cPull, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    zPull_kIncl, ← Category.assoc, ← Functor.map_comp, Adjunction.homEquiv_naturality_left,
    qAdj, Equiv.apply_symm_apply, Category.assoc]

/-- **`cPull` is the abstract constant-sheaf pullback iso.** -/
theorem cPull_eq : cPull k g = (constPullIso g (AddCommGrpCat.of k)).hom := by
  apply (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}
    isTerminalTop).comp (oAdj g)).homEquiv _ _).injective
  rw [constPullIso, Iso.app_hom, Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.comp_homEquiv,
    Equiv.trans_apply, Adjunction.homEquiv_unit]
  have hm : Function.Injective (((constantSheafIsoZ0_affPt (A := B) k).hom ≫
      kIncl k (paraNormal_affPt (A := B))).hom.app (op ⊤)) := by
    intro a b h
    have h' := kIncl_app_injective k (paraNormal_affPt (A := B)) ⊤ h
    have hinv : ∀ a, (constantSheafIsoZ0_affPt (A := B) k).inv.hom.app (op ⊤)
        ((constantSheafIsoZ0_affPt (A := B) k).hom.hom.app (op ⊤) a) = a := fun a => by
      change (((constantSheafIsoZ0_affPt (A := B) k).hom ≫ (constantSheafIsoZ0_affPt (A := B) k).inv).hom.app
        (op ⊤)) a = a
      rw [Iso.hom_inv_id]
      rfl
    rw [← hinv a, ← hinv b]
    exact congrArg _ h'
  have hu : ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of (AffPt B))) AddCommGrpCat.{0}
      isTerminalTop).ofNatIsoRight (pushSecIso g).symm).unit.app (AddCommGrpCat.of k) =
      (constantSheafAdj (Opens.grothendieckTopology (TopCat.of (AffPt B))) AddCommGrpCat.{0}
        isTerminalTop).unit.app (AddCommGrpCat.of k) := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]
    rfl
  refine Eq.trans ?_ hu.symm
  have : Mono (((constantSheafIsoZ0_affPt (A := B) k).hom ≫ kIncl k (paraNormal_affPt (A := B))).hom.app
      (op ⊤)) := (AddCommGrpCat.mono_iff_injective _).2 hm
  refine (cancel_mono (((constantSheafIsoZ0_affPt (A := B) k).hom ≫
    kIncl k (paraNormal_affPt (A := B))).hom.app (op ⊤))).1 ?_
  have e1 := congrArg (fun φ => φ.hom.app (op ⊤)) (homEquiv_cPull k g)
  have e2 := congrArg (fun φ => φ.app (op ⊤))
    (toSheafify_constantSheafIsoZ0 k (paraNormal_affPt (A := A)) (fun x O hx => hpath_affPt x O hx))
  have e3 := congrArg (fun φ => φ.app (op ⊤))
    (toSheafify_constantSheafIsoZ0 k (paraNormal_affPt (A := B)) (fun x O hx => hpath_affPt x O hx))
  simp only at e1 e2 e3
  have eA : (constantSheafAdj (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}
      isTerminalTop).unit.app (AddCommGrpCat.of k) ≫ (constantSheafIsoZ0_affPt (A := A) k).hom.hom.app (op ⊤) =
      (constZ k (paraNormal_affPt (A := A))).app (op ⊤) := by
    rw [← e2]; rfl
  have eB : (constantSheafAdj (Opens.grothendieckTopology (TopCat.of (AffPt B))) AddCommGrpCat.{0}
      isTerminalTop).unit.app (AddCommGrpCat.of k) ≫ (constantSheafIsoZ0_affPt (A := B) k).hom.hom.app (op ⊤) =
      (constZ k (paraNormal_affPt (A := B))).app (op ⊤) := by
    rw [← e3]; rfl
  ext c
  have l1 := ConcreteCategory.congr_hom e1 ((constantSheafAdj (Opens.grothendieckTopology
    (TopCat.of (AffPt A))) AddCommGrpCat.{0} isTerminalTop).unit.app (AddCommGrpCat.of k) c)
  have l2 := ConcreteCategory.congr_hom eA c
  have l3 := ConcreteCategory.congr_hom eB c
  refine (Eq.trans ?_ l1).trans ?_
  · rfl
  change (qSheafPull g k paraNormal_affPt paraNormal_affPt 0).hom.app (op ⊤)
      ((kIncl k (paraNormal_affPt (A := A))).hom.app (op ⊤) ((constantSheafIsoZ0_affPt (A := A) k).hom.hom.app
        (op ⊤) _)) =
    (kIncl k (paraNormal_affPt (A := B))).hom.app (op ⊤) ((constantSheafIsoZ0_affPt (A := B) k).hom.hom.app
        (op ⊤) _)
  have l2' := (ConcreteCategory.comp_apply _ _ c).symm.trans l2
  have l3' := (ConcreteCategory.comp_apply _ _ c).symm.trans l3
  refine (congrArg _ (congrArg _ l2')).trans (Eq.trans ?_ (congrArg _ l3').symm)
  rw [constZ_app_kIncl, constZ_app_kIncl]
  rfl

/-- **The constant-sheaf pullback `cPull` is an isomorphism.** -/
theorem isIso_cPull : IsIso (cPull k g) := by
  rw [cPull_eq]
  infer_instance

/-- **The transfer of a constant-coefficient class is its restriction `resZ`**, up to `ℤ_{g⁻¹U} ≅ g^* ℤ_U`. -/
theorem cTransfer_eq_resZ (U : Opens (TopCat.of (AffPt A))) (n : ℕ) (x : Ext.{0} (freeOpen U) (kX k A) n) :
    cTransfer k g U n x =
      (Ext.mk₀ (freePullOpenIso g U).inv).comp (resZ g (AddCommGrpCat.of k) x) (zero_add n) := by
  rw [cTransfer, cPull_eq]
  rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
