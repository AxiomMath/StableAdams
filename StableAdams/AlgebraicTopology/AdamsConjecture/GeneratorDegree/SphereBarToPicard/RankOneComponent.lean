module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.SelfEquivalenceZeroSpace
import StableAdams.AlgebraicTopology.FundamentalGroupoid.PathComponent
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ZeroSpaceToEvenPicard

@[expose] public section

/-!
# The ordinary fundamental group in the actual literal May rank-one component
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EvenPicardSpectrum StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private sphereBar qZeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable (p : ℕ) [Fact p.Prime]

private abbrev literalOmega := SSet.toTop.obj (qZeroSSet (mayZeroSectionGamma (singularLocalTwoSphere p)))

private abbrev rankOneSet : Set (literalOmega p) :=
  {z | placLiteralMayOmegaComponentRank p (ZerothHomotopy.mk z) = 1}

/-- The actual literal May rank-one subspace is the path component of any of its points. -/
theorem placLiteralMayOmega_rankOne_pathComponent (b : literalOmega p)
    (hb : placLiteralMayOmegaComponentRank p (ZerothHomotopy.mk b) = 1) :
    rankOneSet p = pathComponent b := by
  ext y
  let r := placLiteralMayOmegaComponentRank p
  change r (ZerothHomotopy.mk y) = 1 ↔ Joined b y
  constructor
  · intro hy
    exact Quotient.exact (r.injective (hb.trans hy.symm))
  · intro h
    exact (congrArg r (ZerothHomotopy.sound h.somePath)).symm.trans hb

private theorem inclusion_onPiOne_bijective (b : rankOneSet p) :
    Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(rankOneSet p, literalOmega p)) b) := by
  have atComponent (U : Set (literalOmega p)) (hU : U = pathComponent b.val) (x : U) :
      Function.Bijective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, literalOmega p)) x) := by
    subst U
    exact PathComponent.fundamentalGroupMap_bijective_at b.val x
  exact atComponent _ (placLiteralMayOmega_rankOne_pathComponent p b.val b.property) b

/-- The actual strict lower map induces an isomorphism on ordinary fundamental
groups with its codomain the literal May rank-one subspace. -/
theorem placRankOneSphereBarToLiteralOmegaRankOne_onPiOne_bijective
    (x : SSet.toTop.obj (sphereBar p)) :
    Function.Bijective (FundamentalGroup.map (placRankOneSphereBarToLiteralOmegaRankOne p) x) := by
  let f := placRankOneSphereBarToLiteralOmegaRankOne p
  let i : C(rankOneSet p, literalOmega p) := ⟨Subtype.val, continuous_subtype_val⟩
  have hComp : Function.Bijective (FundamentalGroup.map (i.comp f) x) :=
    placRankOneSphereBarToLiteralOmega_onPiOne_bijective p x
  have hi := inclusion_onPiOne_bijective p (f x)
  rw [FundamentalGroup.map_comp] at hComp
  exact (Function.Bijective.of_comp_iff' hi _).mp hComp

/-- The ordinary equivalence is the homomorphism induced by the actual restricted lower map. -/
def placRankOneSphereBarToLiteralOmegaRankOne_piOneEquiv
    (x : SSet.toTop.obj (sphereBar p)) :
    FundamentalGroup _ x ≃* FundamentalGroup _ (placRankOneSphereBarToLiteralOmegaRankOne p x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (placRankOneSphereBarToLiteralOmegaRankOne p) x)
    (placRankOneSphereBarToLiteralOmegaRankOne_onPiOne_bijective p x)

end StableAdams.PLocalStableAdamsConjecture
