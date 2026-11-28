module

public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.UniverseZero.Shear
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The shear of a special grouplike Γ-space, universe-general

Universe-general version of the universe-`0` shear statements: for a reduced
Barratt–Eccles algebra `C` (any universe) the strict shear `(a, b) ↦ (a, a · b)` is weak
when every vertex is `π₀`-invertible (`sShear_weak`), and for a special grouplike
`B : GammaSpace.{u}` the shear `shG B = (B(p₀), B(fold)) : B(𝟐) → B(𝟏)²` is a weak equivalence
(`shear_weak`), along the universe-general zigzag `B ← WB → R(A_B)`. The binary-power
calculus (`spow2`, `evP`, `powSwapIso`) is universe-general.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp
open StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence (fibIncl weak_of_fibrewise)
open StableAdams.GammaSpaceHomotopyTheory.GammaSpaceShearMap (spow2 evP spow2_evP0 spow2_evP1 spow2_evP0_assoc spow2_evP1_assoc pow2_ext
  comp_spow2 spow2_powMap powSwapIso)
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag
  StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
  StableAdams.SectionedFibrationClassification.BFGamma

/-! ### The strict shear -/

section Strict

variable (C : Tmonad.{u}.Algebra)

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

lemma spow2_sShear {X : SSet.{u}} (a b : X ⟶ U C) :
    spow2 a b ≫ sShear C = spow2 a (lift a b ≫ muHom C) := by
  rw [sShear, comp_spow2, spow2_evP0, ← Category.assoc, comp_lift, spow2_evP0, spow2_evP1]

lemma psiS_fibre (k : (U C) _⦋0⦌) : fibIncl (U C) k ≫ psiS C ≫ fst _ _ = lT k := by
  ext K x
  rfl

theorem psiS_weak (hC : RInv C) : SSetW.IsWeakEquivalence (psiS C) :=
  weak_of_fibrewise (psiS C) (by simp [psiS]) fun k => by
    rw [psiS_fibre]
    exact lT_weak hC k

theorem sShear_weak (hC : RInv C) : SSetW.IsWeakEquivalence (sShear C) := by
  have h : SSetW.IsWeakEquivalence (sShear C ≫ (powSwapIso (U C)).hom) := by
    rw [sShear_conj]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (psiS_weak C hC)
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h

end Strict

/-! ### The shear of a Γ-space -/

section Gamma

variable (B : GammaSpace.{u})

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

/-- **The shear of a special grouplike Γ-space is a weak equivalence.** -/
theorem shear_weak (hB : B.IsSpecial) (hg : IsGrouplike (spB B hB)) :
    SSetW.IsWeakEquivalence (shG B) := by
  have hL := StableAdams.SectionedFibrationClassification.BFGamma.isWeakEquivalence_powMap (zL B) (zL_weak B) 2
  have hR := StableAdams.SectionedFibrationClassification.BFGamma.isWeakEquivalence_powMap (zR B) (zR_weak B hB) 2
  have h2 : SSetW.IsWeakEquivalence (zLm B (FinPt.of 2)) := epsD_weak (XB B) (P 2)
  have hseg : SSetW.IsWeakEquivalence (segW B) := by
    have h := h2.comp (hB 2)
    rw [zLm_seg] at h
    exact SSetW.IsWeakEquivalence.of_comp_left hL h
  have hsh : SSetW.IsWeakEquivalence (shW B) := by
    have h := hseg.comp (hR.comp (sShear_weak (AB B) (rInv_AB B hB hg)))
    rw [← shW_zR] at h
    exact SSetW.IsWeakEquivalence.of_comp_left hR h
  have h := hsh.comp hL
  rw [← zLm_shG] at h
  exact SSetW.IsWeakEquivalence.of_comp_right h2 h

end Gamma

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
