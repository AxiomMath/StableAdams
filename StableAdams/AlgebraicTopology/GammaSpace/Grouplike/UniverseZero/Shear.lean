module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.TrivialBundle
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.UniverseZero.Translation
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.UniverseZero.Associative
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Special
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The shear map of a grouplike special Γ-space is a weak equivalence

For a Γ-space `B`, the shear `sh_B = (B(p₀), B(fold)) : B(𝟐) → B(𝟏)²`. For special grouplike
`B : GammaSpace.{0}`, `sh_B` is a weak equivalence (**`shear_weak`**): along the zigzag
`B ← WB → R(A_B)` it is identified with the strict shear `(a, b) ↦ (a, a · b)` of the rectified
monoid `A_B`, which is weak fibrewise (left translations are weak, `lT_weak` under
`rInv_AB`, and `weak_of_fibrewise`).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GammaSpaceShearMap

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.PowerDiag StableAdams.GammaSpaceHomotopyTheory.PtSSet
 StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Rect
  StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence StableAdams.SectionedFibrationClassification.BFGamma

/-! ### Binary powers -/

section Pow

variable {X Y : SSet.{u}}

/-- The map into `Y²` with components `f`, `g`. -/
def spow2 (f g : X ⟶ Y) : X ⟶ SSetPow Y 2 where
  app K := TypeCat.ofHom fun x => ![f.app K x, g.app K x]
  naturality K L θ := by
    ext x
    funext i
    fin_cases i
    · exact NatTrans.naturality_apply f θ x
    · exact NatTrans.naturality_apply g θ x

/-- Evaluation `Yⁿ → Y` at a coordinate. -/
def evP {n : ℕ} (i : Fin n) : SSetPow Y n ⟶ Y where
  app _ := TypeCat.ofHom fun x => x i
  naturality _ _ _ := rfl

@[reassoc (attr := simp)] lemma spow2_evP0 (f g : X ⟶ Y) : spow2 f g ≫ evP 0 = f := rfl
@[reassoc (attr := simp)] lemma spow2_evP1 (f g : X ⟶ Y) : spow2 f g ≫ evP 1 = g := rfl

lemma pow2_ext {f g : X ⟶ SSetPow Y 2} (h0 : f ≫ evP 0 = g ≫ evP 0) (h1 : f ≫ evP 1 = g ≫ evP 1) :
    f = g := by
  ext K x
  funext i
  fin_cases i
  · exact congrArg (fun φ => φ.app K x) h0
  · exact congrArg (fun φ => φ.app K x) h1

lemma comp_spow2 {W : SSet.{u}} (h : W ⟶ X) (f g : X ⟶ Y) :
    h ≫ spow2 f g = spow2 (h ≫ f) (h ≫ g) := pow2_ext rfl rfl

lemma spow2_powMap {Z : SSet.{u}} (f g : X ⟶ Y) (k : Y ⟶ Z) :
    spow2 f g ≫ StableAdams.SectionedFibrationClassification.BFGamma.powMap k 2 = spow2 (f ≫ k) (g ≫ k) := pow2_ext rfl rfl

/-- `Y² ≅ Y × Y` (coordinates swapped: `x ↦ (x 1, x 0)`). -/
def powSwapIso (Y : SSet.{u}) : SSetPow Y 2 ≅ Y ⊗ Y where
  hom := lift (evP 1) (evP 0)
  inv := spow2 (snd Y Y) (fst Y Y)
  hom_inv_id := pow2_ext rfl rfl
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

end Pow

/-! ### The strict shear -/

section Strict

variable (C : Tmonad.Algebra)

/-- The strict shear `(a, b) ↦ (a, a · b)` of a strict simplicial monoid. -/
def sShear : SSetPow (U C) 2 ⟶ SSetPow (U C) 2 :=
  spow2 (evP 0) (lift (evP 0) (evP 1) ≫ muHom C)

/-- Its fibrewise form `(x, a) ↦ (a · x, a)` over the second factor. -/
def psiS : U C ⊗ U C ⟶ U C ⊗ U C := lift (lift (snd _ _) (fst _ _) ≫ muHom C) (snd _ _)

lemma sShear_conj : sShear C ≫ (powSwapIso (U C)).hom = (powSwapIso (U C)).hom ≫ psiS C := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [sShear, psiS, powSwapIso, Category.assoc, lift_fst, spow2_evP1]
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
  · simp [sShear, psiS, powSwapIso]

lemma spow2_sShear {X : SSet.{0}} (a b : X ⟶ U C) :
    spow2 a b ≫ sShear C = spow2 a (lift a b ≫ muHom C) := by
  rw [sShear, comp_spow2, spow2_evP0, ← Category.assoc, comp_lift, spow2_evP0, spow2_evP1]

lemma psiS_fibre (k : (U C) _⦋0⦌) : TrivialBundleFiberwiseEquivalence.fibIncl (U C) k ≫ psiS C ≫ fst _ _ = lT k := by
  ext K x
  rfl

end Strict

/-! ### The shear of a Γ-space -/

section Gamma

variable (B : GammaSpace.{0})

/-- **The shear** `(B(p₀), B(fold)) : B(𝟐) → B(𝟏)²`. -/
def shG : toSSet.obj (B.obj.obj (FinPt.of 2)) ⟶ SSetPow (toSSet.obj (B.obj.obj (FinPt.of 1))) 2 :=
  spow2 (toSSet.map (B.obj.map (FinPt.proj 2 0))) (toSSet.map (B.obj.map (FinPt.fold 2)))

lemma segalMap_two :
    B.segalMap 2 = spow2 (toSSet.map (B.obj.map (FinPt.proj 2 0)))
      (toSSet.map (B.obj.map (FinPt.proj 2 1))) := pow2_ext rfl rfl

/-- The shear of the middle diagram `WB`. -/
def shW : toSSet.obj ((WB B).A.obj.obj ⟨FinPt.of 2⟩) ⟶
    SSetPow (toSSet.obj ((WB B).A.obj.obj ⟨FinPt.of 1⟩)) 2 :=
  spow2 (labAct (WB B) (FinPt.proj 2 0)) (labAct (WB B) (FinPt.fold 2))

/-- The Segal map of the middle diagram `WB`. -/
def segW : toSSet.obj ((WB B).A.obj.obj ⟨FinPt.of 2⟩) ⟶
    SSetPow (toSSet.obj ((WB B).A.obj.obj ⟨FinPt.of 1⟩)) 2 :=
  spow2 (labAct (WB B) (FinPt.proj 2 0)) (labAct (WB B) (FinPt.proj 2 1))

lemma zLm_shG : zLm B (FinPt.of 2) ≫ shG B = shW B ≫ StableAdams.SectionedFibrationClassification.BFGamma.powMap (zL B) 2 := by
  rw [shG, shW, comp_spow2, spow2_powMap, ← zLm_labAct, ← zLm_labAct]

lemma zLm_seg : zLm B (FinPt.of 2) ≫ B.segalMap 2 = segW B ≫ StableAdams.SectionedFibrationClassification.BFGamma.powMap (zL B) 2 := by
  rw [segalMap_two, segW, comp_spow2, spow2_powMap, ← zLm_labAct, ← zLm_labAct]

lemma shW_zR : shW B ≫ StableAdams.SectionedFibrationClassification.BFGamma.powMap (zR B) 2 = segW B ≫ StableAdams.SectionedFibrationClassification.BFGamma.powMap (zR B) 2 ≫ sShear (AB B) := by
  rw [shW, segW, spow2_powMap, ← Category.assoc, spow2_powMap, spow2_sShear, zR_fold]

end Gamma

end StableAdams.GammaSpaceHomotopyTheory.GammaSpaceShearMap
