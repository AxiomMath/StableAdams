module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.LevelSuspensionMap
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.SuspensionIso
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.TriangularClassFormula
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SequentialMappingCone.OrderedStableSuspension
open SequentialCone StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit Spectrum

variable (E : Spectrum.{u})

def positiveStep (n d : ℕ) : stObj E n d ⟶ stObj (suspension E) n (d + 1) :=
  AddCommGrpCat.ofHom (positiveSuspensionHom E n (d + 1)).toAdditive

theorem positiveStep_transition (n d : ℕ) (a : stObj E n d) :
    stStep (suspension E) n (d + 1) (positiveStep E n d a) =
      -positiveStep E (n + 1) (d + 1) (stStep E n d a) :=
  positive_transition_sign E n d a.toMul

theorem positive_forward_original_tail (q : ℤ) (n d : ℕ)
    (h : (d : ℤ) + 2 = q - 1 + n) (hn : triN (q - 1) ≤ n) (a : stObj E n d) :
    (Positive.sIso E q).hom (stageClass E (q - 1) n d h a) =
      (-1 : ℤ) ^ n • stageClass (suspension E) q n (d + 1) (by omega)
        (positiveStep E n d a) := by
  have hd : triDeg q n = d + 1 := by unfold triDeg; omega
  have ha : triDeg (q - 1) n = d := by unfold triDeg; omega
  rw [stageClass_eq_tri E (q - 1) n d h hn ha,
    stageClass_eq_tri (suspension E) q n (d + 1) _ (by unfold triN at *; omega) hd]
  induction a using Additive.rec with | _ a => ?_
  induction a using Quotient.inductionOn with | h a => ?_
  exact positive_forward_formula E q n d hn hd ha a

theorem positive_forward_original (q : ℤ) (n d : ℕ)
    (h : (d : ℤ) + 2 = q - 1 + n) (a : stObj E n d) :
    (Positive.sIso E q).hom (stageClass E (q - 1) n d h a) =
      (-1 : ℤ) ^ n • stageClass (suspension E) q n (d + 1) (by omega)
        (positiveStep E n d a) := by
  have hn : triN (q - 1) ≤ n + 1 := by unfold triN; omega
  have hs := ConcreteCategory.congr_hom (stageClass_step E (q - 1) n d h) a
  simp only [ConcreteCategory.comp_apply] at hs
  rw [← hs, positive_forward_original_tail E q (n + 1) (d + 1) (by omega) hn]
  have ht := ConcreteCategory.congr_hom
    (stageClass_step (suspension E) q n (d + 1) (by omega)) (positiveStep E n d a)
  simp only [ConcreteCategory.comp_apply, positiveStep_transition, map_neg] at ht
  have he : stageClass (suspension E) q (n + 1) (d + 1 + 1) (by omega)
      (positiveStep E (n + 1) (d + 1) (stStep E n d a)) =
      -stageClass (suspension E) q n (d + 1) (by omega) (positiveStep E n d a) := by
    exact neg_eq_iff_eq_neg.mp ht
  rw [he, pow_succ, mul_smul, neg_one_smul, neg_neg]

end StableAdams.SequentialMappingCone.OrderedStableSuspension
