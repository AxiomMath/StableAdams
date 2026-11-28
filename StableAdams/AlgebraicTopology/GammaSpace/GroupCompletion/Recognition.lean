module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.FundamentalGroup
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.AcyclicFiber.HomotopyGroupBijective
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.IntegerCoefficients
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.SequentialLocalization
import StableAdams.AlgebraicTopology.SerreSpectralSequence.AcyclicFiber.WeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.AcyclicFiber
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.IntegerSequentialLocalization
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PositiveLevels
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen
open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Levels
open StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport

namespace StableAdams.McDuffSegalGroupCompletion

open FibreAcyclic

variable {A B : GammaSpace.{1}} (hA : A.IsSpecial) (hB : B.IsSpecial)
  (hg : IsGrouplike (GrouplikeOmegaSpectrum.spB B hB)) (φ : A ⟶ B)

def Pi0GroupCompletion : Prop :=
  ∀ (G : Type 1) [CommGroup G] (f : (lev (srcSp A hA) 1).π₀ →* G),
    ∃! g : (lev (srcSp B hB) 1).π₀ →* G, g.comp (pi0Can hA hB φ) = f

include hg

theorem nabla_stable_of_fibre_acyclic (hπ : Pi0GroupCompletion hA hB φ)
    (hF : ∀ x : SSet.toTop.obj (PtSSet.toSSet.obj (A.nabla.E 1)), ∀ m, 0 < m →
      Subsingleton (singH (ULift.{1} ℤ) (fiberTop
        (endpointTop (rl (GammaSpace.nablaMap φ) 1))
        (rl (GammaSpace.nablaMap φ) 1 x)) m)) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) := by
  have i1 : PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (A.nabla.E 1))) :=
    StableAdams.ConnectiveComplexKTheory.GammaConnectivity.pathConnectedSpace_nablaLevel A 0
  have i2 : PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (B.nabla.E 1))) :=
    StableAdams.ConnectiveComplexKTheory.GammaConnectivity.pathConnectedSpace_nablaLevel B 0
  have h : Function.Bijective
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (rl (GammaSpace.nablaMap φ) 1)
        (rl_pt (GammaSpace.nablaMap φ) 1)) := by
    have h0 := pi1_bijective_of_pi0_groupCompletion hA hB φ hg hπ
    change Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap
      (rl (GammaSpace.nablaMap φ) 1) (rl_pt (GammaSpace.nablaMap φ) 1)) at h0
    rwa [hgMap_eq_sffc] at h0
  exact nabla_stable_weak_of_one hA hB φ
    (@weak_of_fibre_acyclic _ _ (PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f 1))
      i1 i2 (A.nabla.rb 1) _ (rl_pt (GammaSpace.nablaMap φ) 1) h hF)

theorem nabla_stable_of_integral_seqData (hπ : Pi0GroupCompletion hA hB φ)
    (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌)
    (hS : ∀ q, SeqData (integralActH A hA v q).hom
      (integralActH B hB ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1)))
        integralCoefficient q).hom) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) := by
  apply nabla_stable_of_fibre_acyclic hA hB hg φ hπ
  exact fibre_acyclic_of_fold_seqData hA hB hg φ v
    (fun q => (seqData_integral_iff hA hB φ v q).2 (hS q))

end StableAdams.McDuffSegalGroupCompletion
