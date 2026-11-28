module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.ZigzagOrbitMap
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.RealizationNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the mapping-torus class in the strict Γ-cylinder

`torusClass_natural`: an intertwiner `i : (B, f) ⟶ (B', f')` sends `torusClass f x c` to
`torusClass f' (i x) (i ∘ c)`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

/-- The stable trace only depends on the underlying loop, across equal basepoints. -/
theorem stableTrace_congr_apply (E : Spectrum.{1}) {x y : realizedZero E} (p : Path x x) (q : Path y y)
    (h : ∀ t, p t = q t) : stableTrace E p = stableTrace E q := by
  obtain rfl : x = y := p.source.symm.trans ((h 0).trans q.source)
  exact congrArg (stableTrace E) (Path.ext (funext h))

variable {B B' : GammaSpace.{1}} (f : B ⟶ B) (f' : B' ⟶ B') (i : B ⟶ B') (hi : f ≫ i = i ≫ f')

include hi in
theorem realized_square (y : realizedZero (B.nabla : Spectrum.{1})) :
    ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap i)
        (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f).f 0)) y) =
      ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f').f 0))
        (ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap i) y) := by
  have h := congrArg (fun m : (B.nabla : Spectrum.{1}) ⟶ B'.nabla =>
    ClosedMappingTorus.realizedSpectrumMap m y) (nabla_parallelMap i i hi)
  simpa [ClosedMappingTorus.realizedSpectrumMap, ClosedMappingTorus.realizedEnd] using h

theorem torusClass_natural (x : realizedZero (B.nabla : Spectrum.{1}))
    (c : Path (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f).f 0)) x) x) :
    stableHomotopyGroupMap (GammaSpace.nablaMap (cylMap f f' i hi)) 1 (torusClass f x c) =
      torusClass f' (ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap i) x)
        (ClosedMappingTorus.mapClosingPath
          (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f).f 0)))
          (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f').f 0)))
          (ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap i))
          (realized_square f f' i hi) x c) := by
  have hn := endomorphismComparison_natural f f' i hi
  let T := stableTrace (parallelCylinder (𝟙 B.nabla) (GammaSpace.nablaMap f))
    ((ClosedMappingTorus.loop _ x c).map
      (ClosedMappingTorus.spectrumCompare (GammaSpace.nablaMap f)).continuous)
  have e1 := (ConcreteCategory.congr_hom (stableHomotopyGroupMap_comp (endomorphismComparison f)
    (GammaSpace.nablaMap (cylMap f f' i hi)) 1) T).trans (ConcreteCategory.comp_apply _ _ _)
  have e2 := (ConcreteCategory.congr_hom (stableHomotopyGroupMap_comp
    (StableAdams.HomotopyCoequalizerCylinder.cylinderMap (GammaSpace.nablaMap i) (GammaSpace.nablaMap i)
      ((Category.id_comp _).trans (Category.comp_id _).symm) (nabla_parallelMap i i hi))
    (endomorphismComparison f') 1) T).trans (ConcreteCategory.comp_apply _ _ _)
  have e3 := ConcreteCategory.congr_hom (congrArg (fun m => stableHomotopyGroupMap m 1) hn) T
  have h1 := e1.symm.trans (e3.symm.trans e2)
  unfold torusClass
  refine h1.trans (congrArg _ ?_)
  refine (stableTrace_map _ _).trans (stableTrace_congr_apply _ _ _ fun t => ?_)
  have hl := ClosedMappingTorus.map_loop
    (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f).f 0)))
    (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap f').f 0)))
    (ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap i)) (realized_square f f' i hi) x c
  have hc := DFunLike.congr_fun (ClosedMappingTorus.spectrumCompare_natural (GammaSpace.nablaMap f)
    (GammaSpace.nablaMap f') (GammaSpace.nablaMap i) (nabla_parallelMap i i hi))
    (ClosedMappingTorus.loop _ x c t)
  exact hc.trans (congrArg (ClosedMappingTorus.spectrumCompare (GammaSpace.nablaMap f'))
    (congrArg (fun P : Path _ _ => P t) hl))

end StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
