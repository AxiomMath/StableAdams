module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.Contraction
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.LoopSpace
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

abbrev regularFibre := fibre (regularProjection G hmul) (regularVertex G hmul)
abbrev regularBasepoint := RealizationPiZero.vertex (regularVertex G hmul)

theorem regularUnit_projection :
    regularUnit G hmul ≫ regularProjection G hmul = SSet.const (regularVertex G hmul) := by
  ext Δ σ
  apply (TopCat.toSSetObjEquiv
    (((pointRight G hmul).twoSidedCat (pointAction G)).internalNerve.obj Δ) Δ).injective
  ext t
  exact KArrowFunctor.levelMap_constString _ _ _

theorem regularUnitPoint_projection :
    rz (regularProjection G hmul) (RealizationPiZero.vertex (regularUnitVertex G hmul)) =
      regularBasepoint G hmul := by
  let z : |(Δ[0] : SSet.{u})| := RealizationPiZero.stdSimplexHomeo 0 default
  rw [← realized_vertex_const (regularUnitVertex G hmul) z]
  change rz (regularProjection G hmul) (rz (regularUnit G hmul) z) = _
  rw [rz_comp_apply,regularUnit_projection]
  exact realized_vertex_const _ _

def regularFibreTrack : C(|(regularFibre G hmul : SSet.{u})| × unitInterval,
    |regularBase G hmul|) :=
  (rz (regularProjection G hmul)).comp
    ((regularContraction G hmul).comp
      ⟨fun z => (rz (regularFibre G hmul).ι z.1,z.2), by fun_prop⟩)

theorem regularFibreTrack_zero (x : |(regularFibre G hmul : SSet.{u})|) :
    regularFibreTrack G hmul (x,0) = regularBasepoint G hmul := by
  change rz (regularProjection G hmul) (regularContraction G hmul (_,0)) = _
  rw [regularContraction_zero,regularUnitPoint_projection]

theorem regularFibreTrack_one (x : |(regularFibre G hmul : SSet.{u})|) :
    regularFibreTrack G hmul (x,1) = regularBasepoint G hmul := by
  change rz (regularProjection G hmul) (regularContraction G hmul (_,1)) = _
  rw [regularContraction_one,rz_comp_apply,fibre_ι_comp,KanQuillen.const_eq_comp,
    ← rz_comp_apply]
  exact realized_vertex_const _ _

def regularFibreLoop : C(|(regularFibre G hmul : SSet.{u})|,
    Path (regularBasepoint G hmul) (regularBasepoint G hmul)) where
  toFun x :=
    { toContinuousMap := (regularFibreTrack G hmul).curry x
      source' := regularFibreTrack_zero G hmul x
      target' := regularFibreTrack_one G hmul x }
  continuous_toFun := continuous_induced_rng.2 (regularFibreTrack G hmul).curry.continuous

theorem regularFibreLoop_weak
    (hG : ∀ g : G, IsWeakHomotopyEquivalence (rightMultiply hmul g)) :
    IsWeakHomotopyEquivalence (regularFibreLoop G hmul) := by
  have hp := regularProjection_sharp G hmul hG
  have hc := SignedWordHammockDiagram.Sharp.isHomotopyCartesian_of_isPullback_of_isSharp
    (PuncturedCellRetraction.isPullback_fibre (regularProjection G hmul) (regularVertex G hmul)) hp
  have hr := (isHomotopyCartesian_iff_realized
    (SSet.stdSimplex.isTerminalObj₀.from (regularFibre G hmul : SSet.{u}))
    (regularProjection G hmul) (regularFibre G hmul).ι (SSet.const (regularVertex G hmul))
    (PuncturedCellRetraction.isPullback_fibre (regularProjection G hmul) (regularVertex G hmul)).w.symm).1 hc
  let z : |(Δ[0] : SSet.{u})| := RealizationPiZero.stdSimplexHomeo 0 default
  let H : C(|(regularFibre G hmul : SSet.{u})| × unitInterval, |regularTotal G hmul|) :=
    (regularContraction G hmul).comp
      ⟨fun q => (rz (regularFibre G hmul).ι q.1,q.2), by fun_prop⟩
  refine SegalSpectrification.isWeakHomotopyEquivalence_loop _ _ _ _ _ hr z z
    (rz (regularUnit G hmul)) (regularUnit_weak G hmul)
    (realized_vertex_const _ _) ?_ H ?_ ?_ (regularFibreLoop G hmul) (fun _ _ => rfl)
  · change rz (regularProjection G hmul) (rz (regularUnit G hmul) z) = _
    rw [rz_comp_apply,regularUnit_projection]
    exact realized_vertex_const _ _
  · intro x
    change regularContraction G hmul (_,0) = rz (regularUnit G hmul) z
    rw [regularContraction_zero]
    exact (realized_vertex_const _ _).symm
  · intro x
    exact regularContraction_one G hmul _

def regularSingularLoop : C(|TopCat.toSSet.obj (TopCat.of (StableAdams.SectionedFibrationClassification.KSpace G))|,
    Path (regularBasepoint G hmul) (regularBasepoint G hmul)) :=
  (regularFibreLoop G hmul).comp (rz (regularFibreIso G hmul).hom)

theorem regularSingularLoop_weak
    (hG : ∀ g : G, IsWeakHomotopyEquivalence (rightMultiply hmul g)) :
    IsWeakHomotopyEquivalence (regularSingularLoop G hmul) :=
  (regularFibreLoop_weak G hmul hG).comp (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.LocalizedTwoSphere.PositiveBar
