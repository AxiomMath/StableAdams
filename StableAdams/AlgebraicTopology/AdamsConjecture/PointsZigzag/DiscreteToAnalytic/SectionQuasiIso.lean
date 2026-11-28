module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.TopologicalRegularAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionReduction
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.ComplementFactor
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SphereFactor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The section maps of `ι^{top}` are mod-`p` chain quasi-isomorphisms

For `p ≠ q`, every sphere factor `sphFactorMap E i` of `ι^{top}` is a mod-`p` chain quasi-isomorphism
(`chainQI_sphFactorMap`: rank `0` is a map of terminal simplicial sets, rank `m+1` is `chainQI_sphFactorMap_succ'`), and so, with
the complement factor `chainQI_compFactorMap`, the section map `teichRigPts E J S ≫ topNat.app (rigC PZ CT hRT J S)` of `ι^{top}` is a
mod-`p` chain quasi-isomorphism for every grading `J` and support `S` (`chainQI_iotaTopSec`), with no remaining
hypotheses.
-/

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

instance instSubsingletonXP0 (s : SimplexCategoryᵒᵖ) : Subsingleton (fixedSN.XP 0 s) :=
  haveI : Subsingleton (MX ℂ 0 s) := inferInstanceAs (Subsingleton PUnit)
  (pX 0 s).injective.subsingleton

instance instSubsingletonGP0 : Subsingleton (fixedSN.GP 0) := BlockPres.subsingleton_GP_zero (P := fixedSN)

instance instSubsingletonNorm0 : Subsingleton (Normalizer 0 (Fqbar q)ˣ) :=
  ⟨fun _ _ => SemidirectProduct.ext (funext fun k => k.elim0) (Subsingleton.elim _ _)⟩

/-- The rank-`0` source is terminal. -/
def isTerminal_sphData_zero : IsTerminal (ptDiag (sphData (Fqbar q) 0)) :=
  isTerminalOfSubsingleton _ (fun _ => inferInstanceAs (Subsingleton (PUnit × (Fin _ → Normalizer 0 (Fqbar q)ˣ))))
    (fun _ => (PUnit.unit, fun _ => 1))

/-- The rank-`0` target is terminal. -/
def isTerminal_anXi_zero : IsTerminal (diagSing (topDiag (anXiAct fixedSN 0))) :=
  isTerminalOfSubsingleton _ (fun n => ⟨fun _ _ => (TopCat.toSSetObjEquiv _ n).injective
      (ContinuousMap.ext fun _ => Prod.ext (Subsingleton.elim (α := fixedSN.XP 0 _) _ _)
        (Subsingleton.elim _ _))⟩)
    (fun n => constSimplex n ((pX 0 _).symm PUnit.unit, fun _ => 1))

variable (p : ℕ) [Fact p.Prime] (hpq : p ≠ q)

include hpq

/-- **Every sphere factor of `ι^{top}` is a mod-`p` chain quasi-isomorphism.** -/
theorem chainQI_sphFactorMap (i : ℕ) : ChainQI (ZMod p) (sphFactorMap E i) := by
  cases i with
  | zero =>
    have : IsIso (sphFactorMap E 0) :=
      ⟨⟨isTerminal_sphData_zero.from _, isTerminal_sphData_zero.hom_ext _ _, isTerminal_anXi_zero.hom_ext _ _⟩⟩
    exact chainQI_of_isIso _ _
  | succ m => exact chainQI_sphFactorMap_succ' E m p hpq

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The section maps of `ι^{top}` are mod-`p` chain quasi-isomorphisms**, for every grading and support. -/
theorem chainQI_iotaTopSec :
    ChainQI (ZMod p) (teichRigPts E J S ≫ topNat.app (FullDomain.rigC PZ CT hRT J S)) :=
  chainQI_iotaTopSec_of_factors E J S (ZMod p) (fun k => chainQI_sphFactorMap E p hpq (J (sEnum S k)))
    (chainQI_compFactorMap E p J S hpq)

end StableAdams.ArithmeticFractureSquare.PointNerve
