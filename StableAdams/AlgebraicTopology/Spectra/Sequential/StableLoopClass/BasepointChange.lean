module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupEquiv
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofMap
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.MappingTorusLoopClass StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology.Homotopy

universe u

namespace StableAdams.PLocalStableAdamsConjecture

theorem stableTrace_basepointChange (spectrum : Spectrum.{u}) {x y : |toSSet.obj (spectrum.E 0)|}
    (path : Path x y) (source : Path x x) (target : Path y y)
    (transported : basepointChange path 1 ⟦(genLoopEquivOfUnique (Fin 1)).symm source⟧ =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm target⟧) :
    stableTrace spectrum source = stableTrace spectrum target :=
  (StableAdams.MappingTorusLoopClass.stableTrace_basepointChange spectrum path source target transported).symm

theorem stableTrace_at_mark_to_strictZero {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum)
    {x : realizedZero E} (path : Path x (E.rb 0)) (source : Path x x)
    (target : Path (E.rb 0) (E.rb 0))
    (transported : basepointChange path 1 ⟦(genLoopEquivOfUnique (Fin 1)).symm source⟧ =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm target⟧) :
    stableTrace E source =
      stableFundamentalGroupAt hE (E.rb 0) (Additive.ofMul (FundamentalGroup.fromPath ⟦target⟧)) :=
  (StableAdams.PLocalStableAdamsConjecture.stableTrace_basepointChange E path source target transported).trans (stableTrace_at_zero_eq hE target)

end StableAdams.PLocalStableAdamsConjecture
