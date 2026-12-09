module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.ContractionProjection
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Simplicial MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.ArithmeticFractureSquare.SingRealHomotopy StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

def realPrism {A B : SSet.{u}} (h : A ⊗ Δ[1] ⟶ B) : C(|A| × unitInterval, |B|) :=
  ⟨fun z => rz h ((productHomeoOfCompact _ Δ[1]).symm (z.1,intervalHomeo z.2)),
    (rz h).continuous.comp ((productHomeoOfCompact _ _).symm.continuous.comp
      (continuous_fst.prodMk (intervalHomeo.continuous.comp continuous_snd)))⟩

theorem realPrism_post {A B C : SSet.{u}} (h : A ⊗ Δ[1] ⟶ B) (f : B ⟶ C)
    (x : |A|) (t : unitInterval) :
    realPrism (h ≫ f) (x,t) = rz f (realPrism h (x,t)) :=
  (rz_comp_apply h f _).symm

theorem realPrism_pre {A B C : SSet.{u}} (f : A ⟶ B) (h : B ⊗ Δ[1] ⟶ C)
    (x : |A|) (t : unitInterval) :
    realPrism (f ▷ Δ[1] ≫ h) (x,t) = realPrism h (rz f x,t) := by
  have he :
      (coordEquiv _ _).symm (rz f x, intervalHomeo t) =
      rz (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ((coordEquiv _ _).symm (x,intervalHomeo t)) := by
    rw [Equiv.symm_apply_eq, coordEquiv_apply, coord_naturality, ← coordEquiv_apply,
      Equiv.apply_symm_apply]
    simp [rz]
  change rz (f ▷ Δ[1] ≫ h) ((coordEquiv _ _).symm (x,intervalHomeo t)) =
    rz h ((coordEquiv _ _).symm (rz f x,intervalHomeo t))
  rw [he,tensorHom_id,rz_comp_apply]

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  [UCompactlyGeneratedSpace.{u} G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

def positiveBaseVertex : (singularBar G hmul) _⦋0⦌ :=
  (barCategory G hmul).singBase PUnit.unit _

abbrev positiveBasepoint := vertex (positiveBaseVertex G hmul)

theorem constantFunctor_constant :
    (constantFunctor G hmul).singNerveMap = SSet.const (positiveBaseVertex G hmul) := by
  ext Δ σ
  apply (TopCat.toSSetObjEquiv ((barCategory G hmul).internalNerve.obj Δ) Δ).injective
  ext t
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  apply ArrowCat.hom_ext
  refine Eq.trans ?_ (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
  rfl

theorem positiveTrack_zero (x : |(parameterCategory G).singNerve|) :
    realPrism (positivePrism G hmul) (x,0) = positiveBasepoint G hmul := by
  change rz (positivePrism G hmul) ((productHomeoOfCompact _ Δ[1]).symm
    (x,intervalHomeo 0)) = _
  rw [intervalHomeo_zero,productHomeo_symm_endPt,rz_comp_apply]
  change rz (SSet.ι₀ ≫ positivePrism G hmul) x = _
  rw [positivePrism_zero,constantFunctor_constant,const_eq_comp,← rz_comp_apply]
  exact realized_vertex_const _ _

theorem positiveTrack_one (x : |(parameterCategory G).singNerve|) :
    realPrism (positivePrism G hmul) (x,1) = positiveBasepoint G hmul := by
  change rz (positivePrism G hmul) ((productHomeoOfCompact _ Δ[1]).symm
    (x,intervalHomeo 1)) = _
  rw [intervalHomeo_one,productHomeo_symm_endPt,rz_comp_apply]
  change rz (SSet.ι₁ ≫ positivePrism G hmul) x = _
  rw [positivePrism_one,constantFunctor_constant,const_eq_comp,← rz_comp_apply]
  exact realized_vertex_const _ _

def positiveLoop : C(|(parameterCategory G).singNerve|,
    Path (positiveBasepoint G hmul) (positiveBasepoint G hmul)) where
  toFun x :=
    { toContinuousMap := (realPrism (positivePrism G hmul)).curry x
      source' := positiveTrack_zero G hmul x
      target' := positiveTrack_one G hmul x }
  continuous_toFun := continuous_induced_rng.2 (realPrism (positivePrism G hmul)).curry.continuous

theorem baseIso_point :
    rz (regularBaseIso G hmul).hom (regularBasepoint G hmul) = positiveBasepoint G hmul := by
  rw [← vertex_naturality]
  rfl

def regularLoopHomeo :
    Path (regularBasepoint G hmul) (regularBasepoint G hmul) ≃ₜ
      Path (positiveBasepoint G hmul) (positiveBasepoint G hmul) :=
  StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.pathHomeo (TopCat.homeoOfIso (SSet.toTop.mapIso (regularBaseIso G hmul)))
    (baseIso_point G hmul)

theorem positiveLoop_regular_binding :
    (regularLoopHomeo G hmul : C(_, _)).comp (regularSingularLoop G hmul) =
      (positiveLoop G hmul).comp (rz (fromKParameter G)) := by
  ext x : 1
  apply Path.ext
  funext t
  have h := congrArg (fun f => realPrism f (x,t)) (regular_projection_positive_prism G hmul)
  rw [realPrism_pre,realPrism_pre,realPrism_post] at h
  change rz (regularBaseIso G hmul).hom
    (rz (regularProjection G hmul)
      (regularContraction G hmul
        (rz (regularFibre G hmul).ι (rz (regularFibreIso G hmul).hom x),t))) =
    realPrism (positivePrism G hmul) (rz (fromKParameter G) x,t)
  simpa only [← rz_comp_apply, realPrism, regularContraction, ContinuousMap.coe_mk] using h

def parameterKHomeo : KSpace G ≃ₜ G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_kspace_val
  continuous_invFun := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff G G id).1 continuous_id

theorem fromKParameter_isIso : IsIso (fromKParameter G) := by
  let e : TopCat.of (KSpace G) ≅ TopCat.of G := TopCat.isoOfHomeo (parameterKHomeo G)
  change IsIso (TopCat.toSSet.map e.hom ≫ (parameterIso G).inv)
  infer_instance

theorem positiveLoop_weak
    (hG : ∀ g : G, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (rightMultiply hmul g)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (positiveLoop G hmul) := by
  have h := (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (regularLoopHomeo G hmul)).comp
    (regularSingularLoop_weak G hmul hG)
  rw [positiveLoop_regular_binding] at h
  letI := fromKParameter_isIso G
  exact (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp_iff_right
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (fromKParameter G))).1 h

def singularPositiveLoop : C(|TopCat.toSSet.obj (TopCat.of G)|,
    Path (positiveBasepoint G hmul) (positiveBasepoint G hmul)) :=
  (positiveLoop G hmul).comp (rz (parameterIso G).inv)

theorem singularPositiveLoop_weak
    (hG : ∀ g : G, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (rightMultiply hmul g)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (singularPositiveLoop G hmul) :=
  (positiveLoop_weak G hmul hG).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.LocalizedTwoSphere.PositiveBar
