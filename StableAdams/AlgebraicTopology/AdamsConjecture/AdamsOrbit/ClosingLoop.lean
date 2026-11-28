module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.BarOrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.Generator
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.UniversalCylinder
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClassNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

namespace StableAdams.PLocalStableAdamsConjecture

set_option quotPrecheck false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "args" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "inc" => RankOneFractureZero.incl p args (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "action" => (RankOneFractureZero.adams p args (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).f
local notation "edgeAction" => RankOneFractureZero.f₁ p args (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "vertex" => closedVertex p q hpq
local notation "edge" => closedClosing p q hpq

theorem originalClosingLoop_eq_forwardTorusClass :
    ∃ closing, stableTrace _ (originalClosingLoop p args (completedPointBaseVertex p) (pairingBaseVertex p)
        (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) vertex edge) =
      torusClass action ((SSet.toTop.map inc).hom (RealizationPiZero.vertex vertex)) closing := by
  let point := RealizationPiZero.vertex vertex
  let path := (RankOneFractureClose.closingPath p args (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) vertex edge).cast
    (RealizationPiZero.vertex_naturality edgeAction vertex).symm rfl
  have square := RankOneFractureZero.incl_adams p args (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  have mapped := ClosedMappingTorus.map_loop (ClosedMappingTorus.realizedEnd edgeAction)
    (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap action).f 0)))
    (SSet.toTop.map inc).hom (ClosedMappingTorus.realized_intertwines _ _ square) point path
  have compared := segalRankOneUniversalCompare_loop p args (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) vertex edge
  refine ⟨ClosedMappingTorus.mapClosingPath _ _ (SSet.toTop.map inc).hom
    (ClosedMappingTorus.realized_intertwines _ _ square) point path, ?_⟩
  unfold torusClass
  rw [stableTrace_map]
  apply stableTrace_congr_apply
  intro time
  exact (congrArg (fun loop => (loop : Path _ _) time) compared).symm.trans
    (congrArg (fun value => ClosedMappingTorus.realizedSpectrumMap (endomorphismComparison action)
      (ClosedMappingTorus.spectrumCompare (GammaSpace.nablaMap action) value))
      (congrArg (fun loop => (loop : Path _ _) time) mapped))

end StableAdams.PLocalStableAdamsConjecture
