module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowTarget
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowSource
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev Y (p : ℕ) := (specY (WJp p)).obj (CoCart.pt 1)
private abbrev localize (p : ℕ) := (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)

abbrev originalF4NativeInitialEdge :=
  (nerve.edgeMk (nativeF4InitialGrothFiber (X p) J g)).map (localize p)

abbrev originalF4NativeTerminalEdge :=
  (nerve.edgeMk (nativeF4TerminalGrothFiber (X p) J g)).map (localize p)

set_option maxHeartbeats 1000000 in
theorem nativeF4LocalizedSimplex_source_eq :
    (Y p).δ 1 (originalF4NativeInitialEdge p J g).edge =
      (Y p).δ 1 (originalF4NativeTerminalEdge p J g).edge :=
  (originalF4NativeInitialEdge p J g).src_eq.trans
    ((congrArg (lvn p 1) (nativeF4GrothFiber_source_eq (X p) J g)).trans
      (originalF4NativeTerminalEdge p J g).src_eq.symm)

set_option maxHeartbeats 1000000 in
theorem nativeF4LocalizedSimplex_target_eq :
    (Y p).δ 0 (originalF4NativeInitialEdge p J g).edge =
      (Y p).δ 0 (originalF4NativeTerminalEdge p J g).edge :=
  (originalF4NativeInitialEdge p J g).tgt_eq.trans
    ((congrArg (lvn p 1) (nativeF4GrothFiber_target_eq (X p) J g)).trans
      (originalF4NativeTerminalEdge p J g).tgt_eq.symm)

end StableAdams.EvenPicardSpectrum.MayRectification
