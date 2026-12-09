module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive-level comparison with ordered stable groups

The actual ordered map identifies positive homotopy groups at positive levels
of a positive Ω-spectrum with the corresponding stable groups. In particular,
stable degree one is the second homotopy group of the first spectrum level.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.LevelToStableHomotopyGroup
open scoped Topology.Homotopy Simplicial
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The literal ordered map is bijective in positive levels and positive homotopy degrees. -/
theorem levelToOrdered_bijective_pos (E : Spectrum.{u})
    (hE : IsPositiveOmegaSpectrum E) (n k : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (levelToOrdered E n (k + 1)) := by
  let q := orderedDegree n (k + 1)
  let t := tailIndex n (k + 1)
  have hs : ∀ j, t ≤ j →
      Function.Bijective ((E.stableDiagram q).map (homOfLE (Nat.le_succ j))) := by
    intro j hj
    rw [stableDiagram_map_succ]
    exact (Additive.ofMul.bijective.comp
      (bijective_suspMap_pos hE (stableN0 q + j) (stableS0 q + j + 1)
        (by have ht := tail_level n (k + 1); change stableN0 q + t = n + 2 at ht; omega))).comp
      Additive.toMul.bijective
  have hi := bijective_colimit_ι_from (E.stableDiagram q) t
    (bijective_map_of_succ_from (E.stableDiagram q) t hs)
  have ht : Function.Bijective (twoSusp E n (k + 1)) :=
    (bijective_suspMap_pos hE (n + 1) (k + 1) (by omega)).comp
      (bijective_suspMap_pos hE n k hn)
  exact (hi.comp (stageCast E q t (n + 2) (k + 1)
    (tail_level n (k + 1)) (tail_offset n (k + 1))).bijective).comp
      (Additive.ofMul.bijective.comp ht)

/-- The actual ordered map on a positive homotopy group, written additively. -/
def positiveLevelToOrdered (E : Spectrum.{u}) (n k : ℕ) :
    Additive (HomotopyGroup (Fin (k + 1)) (|toSSet.obj (E.E n)|) (E.rb n)) →+
      E.stableHomotopyGroup (orderedDegree n (k + 1)) where
  toFun a := levelToOrdered E n (k + 1) (Additive.toMul a)
  map_zero' := by
    change tailLeg E n (k + 1) (Additive.ofMul (twoSusp E n (k + 1) 1)) = 0
    rw [← twoSuspHom_apply E n k, map_one]
    exact map_zero _
  map_add' a b := levelToOrdered_mul E n k (Additive.toMul a) (Additive.toMul b)

/-- Positive-level homotopy groups agree with the literal ordered stable groups. -/
def positiveLevelOrderedEquiv (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E)
    (n k : ℕ) (hn : 1 ≤ n) :
    Additive (HomotopyGroup (Fin (k + 1)) (|toSSet.obj (E.E n)|) (E.rb n)) ≃+
      E.stableHomotopyGroup (orderedDegree n (k + 1)) :=
  AddEquiv.ofBijective (positiveLevelToOrdered E n k)
    ((levelToOrdered_bijective_pos E hE n k hn).comp Additive.toMul.bijective)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
