module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.RectificationHomology
public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rectified translations are the Γ-fold action, on integral homology

For a special Γ-space `B` (universe `0`) and a vertex `w₀` of the middle object `WB B(𝟏)`:

* `inclV X v : X ⟶ X²`, `x ↦ (v, x)`; **`actH B hB v q`**: the action of a vertex `v` of `B(𝟏)` on `H_q(B(𝟏))`
  through the Γ-structure, `H(inclV v) ≫ H(segal)⁻¹ ≫ H(B(fold))` (the Segal map `B(𝟐) → B(𝟏)²` is an integral
  homology isomorphism since `B` is special);
* `segW`, **`weak_segW`**: the Segal map of the middle object is weak (by `zLm_labAct`, from that of `B`);
* **`eH_lT`**: under the homology isomorphism `eH : H_q(U(AB B)) ≅ H_q(B(𝟏))`, left translation
  `GrouplikeOmegaSpectrum.lT (zR w₀)` of the strict rectified monoid (which is right translation `rTr` of `sMon (AB B)`) becomes the
  Γ-fold action `actH (zL w₀)`.
  The proof uses `zR_fold` (the identity-labelled fold becomes the strict product) and `zLm_labAct`
  (the left leg commutes with every identity-labelled operator).
-/

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.ConnectiveComplexKTheory.HomologicalFibre

/-- `x ↦ (v, x)`. -/
def inclV (X : SSet.{0}) (v : X _⦋0⦌) : X ⟶ SSetPow X 2 where
  app k := TypeCat.ofHom fun x => ![X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op v, x]
  naturality k l θ := by
    ext x
    funext i
    fin_cases i
    · change X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op v =
        X.map θ (X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op v)
      change _ = (X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op ≫ X.map θ) v
      rw [← Functor.map_comp]
      congr 2
    · rfl

variable (B : GammaSpace.{0}) (hB : B.IsSpecial)

/-- `B(fold) : B(𝟐) → B(𝟏)`. -/
abbrev foldB : PtSSet.toSSet.obj (B.obj.obj (FinPt.of 2)) ⟶ PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1)) :=
  PtSSet.toSSet.map (B.obj.map (FinPt.fold 2))

/-- **The Γ-fold action of a vertex on integral homology.** -/
def actH (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    (SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) Zc q : ModuleCat ℤ) ⟶
      SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) Zc q :=
  have := isIso_homologyMap_of_weak (B.segalMap 2) (hB 2) q
  SSet.homologyMap (inclV _ v) Zc q ≫ inv (SSet.homologyMap (B.segalMap 2) Zc q) ≫
    SSet.homologyMap (foldB B) Zc q

/-! ### The middle object -/

/-- The Segal map of the middle object at `𝟐`. -/
def segW : PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 2)) ⟶
    SSetPow (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) 2 where
  app k := TypeCat.ofHom fun w i => (labAct (WB B) (FinPt.proj 2 i)).app k w
  naturality k l θ := by
    ext w
    funext i
    exact ConcreteCategory.congr_hom ((labAct (WB B) (FinPt.proj 2 i)).naturality θ) w

lemma segW_zL : segW B ≫ StableAdams.GammaSpaceHomotopyTheory.powMap (UniverseGeneralGammaRectification.zL B) 2 = zLm B (FinPt.of 2) ≫ B.segalMap 2 := by
  ext k w
  funext i
  exact congrArg (fun φ => φ.app k w) (zLm_labAct B (FinPt.proj 2 i))

theorem weak_segW (hB : B.IsSpecial) : SSetW.IsWeakEquivalence (segW B) := by
  have h2 : SSetW.IsWeakEquivalence (zLm B (FinPt.of 2)) := Rect.epsD_weak (XB B) (PiSegal.P 2)
  refine SSetW.IsWeakEquivalence.of_comp_left (StableAdams.GammaSpaceHomotopyTheory.isWeakEquivalence_powMap (UniverseGeneralGammaRectification.zL_weak B) 2) ?_
  rw [segW_zL]
  exact h2.comp (hB 2)

/-- The pair of `zR`-coordinates. -/
def pairR : SSetPow (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) 2 ⟶ U (AB B) ⊗ U (AB B) :=
  lift
    ({ app := fun k => TypeCat.ofHom fun z => (UniverseGeneralGammaRectification.zR B).app k (z 0)
       naturality := fun k l θ => by
         ext z
         exact ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zR B).naturality θ) (z 0) })
    ({ app := fun k => TypeCat.ofHom fun z => (UniverseGeneralGammaRectification.zR B).app k (z 1)
       naturality := fun k l θ => by
         ext z
         exact ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zR B).naturality θ) (z 1) })

lemma segW_pairR : segW B ≫ pairR B ≫ muHom (AB B) = labAct (WB B) (FinPt.fold 2) ≫ UniverseGeneralGammaRectification.zR B := by
  rw [UniverseGeneralGammaRectification.zR_fold]
  rfl

variable {B} in
lemma zR_lT (w₀ : (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌) :
    UniverseGeneralGammaRectification.zR B ≫ GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀) = inclV _ w₀ ≫ pairR B ≫ muHom (AB B) := by
  ext k x
  change mul (GrouplikeOmegaSpectrum.dg k ((UniverseGeneralGammaRectification.zR B).app _ w₀)) ((UniverseGeneralGammaRectification.zR B).app k x) =
    mul ((UniverseGeneralGammaRectification.zR B).app k ((PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))).map
      (SimplexCategory.const k.unop ⦋0⦌ 0).op w₀)) ((UniverseGeneralGammaRectification.zR B).app k x)
  congr 1
  exact (ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zR B).naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op) w₀).symm

variable {B} in
lemma zL_inclV (w₀ : (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌) :
    UniverseGeneralGammaRectification.zL B ≫ inclV _ ((UniverseGeneralGammaRectification.zL B).app _ w₀) = inclV _ w₀ ≫ StableAdams.GammaSpaceHomotopyTheory.powMap (UniverseGeneralGammaRectification.zL B) 2 := by
  ext k x
  funext i
  fin_cases i
  · exact (ConcreteCategory.congr_hom ((UniverseGeneralGammaRectification.zL B).naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op) w₀).symm
  · rfl

/-! ### The intertwining -/

/-- **Rectified translation is the Γ-fold action on integral homology.** -/
theorem eH_lT (w₀ : (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌) (q : ℕ) :
    SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀)) Zc q ≫ (eH B hB q).hom =
      (eH B hB q).hom ≫ actH B hB ((UniverseGeneralGammaRectification.zL B).app _ w₀) q := by
  have iR := isIso_homologyMap_of_weak (UniverseGeneralGammaRectification.zR B) (UniverseGeneralGammaRectification.zR_weak B hB) q
  have iL := isIso_homologyMap_of_weak (UniverseGeneralGammaRectification.zL B) (UniverseGeneralGammaRectification.zL_weak B) q
  have iS := isIso_homologyMap_of_weak (segW B) (weak_segW B hB) q
  have iB := isIso_homologyMap_of_weak (B.segalMap 2) (hB 2) q
  set T := SSet.homologyMap (inclV _ w₀) Zc q ≫ inv (SSet.homologyMap (segW B) Zc q) ≫
    SSet.homologyMap (labAct (WB B) (FinPt.fold 2)) Zc q with hT
  -- the right leg
  have hA : SSet.homologyMap (UniverseGeneralGammaRectification.zR B) Zc q ≫ SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀)) Zc q =
      T ≫ SSet.homologyMap (UniverseGeneralGammaRectification.zR B) Zc q := by
    have e1 := congrArg (fun g => SSet.homologyMap g Zc q) (zR_lT w₀)
    have e2 := congrArg (fun g => SSet.homologyMap g Zc q) (segW_pairR B)
    simp only [SSet.homologyMap_comp] at e1 e2
    have e3 : SSet.homologyMap (pairR B) Zc q ≫ SSet.homologyMap (muHom (AB B)) Zc q =
        inv (SSet.homologyMap (segW B) Zc q) ≫ SSet.homologyMap (labAct (WB B) (FinPt.fold 2)) Zc q ≫
          SSet.homologyMap (UniverseGeneralGammaRectification.zR B) Zc q := by
      rw [IsIso.eq_inv_comp, e2]
    rw [e1, e3, hT]
    simp only [Category.assoc]
  -- the left leg
  have hB' : SSet.homologyMap (UniverseGeneralGammaRectification.zL B) Zc q ≫ actH B hB ((UniverseGeneralGammaRectification.zL B).app _ w₀) q =
      T ≫ SSet.homologyMap (UniverseGeneralGammaRectification.zL B) Zc q := by
    have e1 := congrArg (fun g => SSet.homologyMap g Zc q) (zL_inclV w₀)
    have e2 := congrArg (fun g => SSet.homologyMap g Zc q) (segW_zL B)
    have e4 := congrArg (fun g => SSet.homologyMap g Zc q) (zLm_labAct B (FinPt.fold 2))
    simp only [SSet.homologyMap_comp] at e1 e2 e4
    have e3 : SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.powMap (UniverseGeneralGammaRectification.zL B) 2) Zc q ≫ inv (SSet.homologyMap (B.segalMap 2) Zc q) =
        inv (SSet.homologyMap (segW B) Zc q) ≫ SSet.homologyMap (zLm B (FinPt.of 2)) Zc q := by
      rw [IsIso.comp_inv_eq, Category.assoc, ← e2, IsIso.inv_hom_id_assoc]
    simp only [actH, hT]
    rw [← Category.assoc, e1, Category.assoc, ← Category.assoc (SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.powMap _ 2) Zc q), e3]
    simp only [Category.assoc]
    rw [e4]
  have hA' : SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ w₀)) Zc q =
      inv (SSet.homologyMap (UniverseGeneralGammaRectification.zR B) Zc q) ≫ T ≫ SSet.homologyMap (UniverseGeneralGammaRectification.zR B) Zc q :=
    (IsIso.eq_inv_comp _).2 hA
  simp only [eH, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  rw [hA', Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, hB']

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar
