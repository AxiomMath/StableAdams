module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.PointFactor
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RealizedHomotopy
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ArithmeticFractureSquare.SingRealHomotopy

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

abbrev regularCategory := (diagonalRegular G hmul).twoSidedCat (pointAction G)

def regularUnitVertex : (regularTotal G hmul) _⦋0⦌ :=
  (regularCategory G hmul).singBase ((1,PUnit.unit),PUnit.unit) _

def regularUnit : (Δ[0] : SSet.{u}) ⟶ regularTotal G hmul :=
  SSet.const (regularUnitVertex G hmul)

theorem point_singular_subsingleton (Δ : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{u+1})).obj Δ) :=
  ⟨fun a b => (TopCat.toSSetObjEquiv _ Δ).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

theorem regularUnit_weak : SSetW.IsWeakEquivalence (regularUnit G hmul) := by
  have hi : ∀ Δ, IsIso ((regularUnit G hmul ≫ regularAugmentation G hmul).app Δ) := by
    intro Δ
    apply (isIso_iff_bijective _).2
    constructor
    · intro a b _
      apply SSet.stdSimplex.objEquiv.injective
      exact Subsingleton.elim _ _
    · intro y
      refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), ?_⟩
      exact @Subsingleton.elim _ (point_singular_subsingleton Δ) _ _
  letI := hi
  haveI := NatIso.isIso_of_isIso_app (regularUnit G hmul ≫ regularAugmentation G hmul)
  exact SSetW.IsWeakEquivalence.of_comp_left (regularAugmentation_weak G hmul)
    (SSetW.isWeakEquivalence_of_isIso _)

def regularContractionPrism : regularTotal G hmul ⊗ Δ[1] ⟶ regularTotal G hmul :=
  (regularTotalIso G hmul).hom ▷ Δ[1] ≫
    (ptContraction hmul).homotopyMap ≫ (regularTotalIso G hmul).inv

theorem regularContractionPrism_one :
    SSet.ι₁ ≫ regularContractionPrism G hmul = 𝟙 _ := by
  rw [regularContractionPrism, ← Category.assoc, SSet.ι₁_comp,
    Category.assoc, ← Category.assoc SSet.ι₁, (ptContraction hmul).homotopyMap_ι₁,
    KArrowFunctor.singNerveMap_id, Category.id_comp, Iso.hom_inv_id]

theorem regularContractionPrism_zero :
    SSet.ι₀ ≫ regularContractionPrism G hmul = SSet.const (regularUnitVertex G hmul) := by
  rw [regularContractionPrism, ← Category.assoc, SSet.ι₀_comp,
    Category.assoc, ← Category.assoc SSet.ι₀, (ptContraction hmul).homotopyMap_ι₀]
  ext Δ σ
  apply (TopCat.toSSetObjEquiv ((regularCategory G hmul).internalNerve.obj Δ) Δ).injective
  ext t
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  apply ArrowCat.hom_ext
  refine Eq.trans ?_ (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
  rfl

def regularContraction : C(|regularTotal G hmul| × unitInterval, |regularTotal G hmul|) :=
  ⟨fun p => rz (regularContractionPrism G hmul)
      ((ProdSimplex.productHomeoOfCompact _ Δ[1]).symm (p.1,intervalHomeo p.2)),
    (rz (regularContractionPrism G hmul)).continuous.comp
      ((ProdSimplex.productHomeoOfCompact _ _).symm.continuous.comp
        (continuous_fst.prodMk (intervalHomeo.continuous.comp continuous_snd)))⟩

theorem regularContraction_zero (x : |regularTotal G hmul|) :
    regularContraction G hmul (x,0) =
      RealizationPiZero.vertex (regularUnitVertex G hmul) := by
  change rz (regularContractionPrism G hmul)
    ((ProdSimplex.productHomeoOfCompact _ Δ[1]).symm (x,intervalHomeo 0)) = _
  rw [intervalHomeo_zero,productHomeo_symm_endPt,rz_comp_apply]
  change rz (SSet.ι₀ ≫ regularContractionPrism G hmul) x = _
  rw [regularContractionPrism_zero]
  rw [KanQuillen.const_eq_comp, ← rz_comp_apply]
  exact StableAdams.ArithmeticFractureSquare.CanonicalFibreSource.realized_vertex_const _ _

theorem regularContraction_one (x : |regularTotal G hmul|) :
    regularContraction G hmul (x,1) = x := by
  change rz (regularContractionPrism G hmul)
    ((ProdSimplex.productHomeoOfCompact _ Δ[1]).symm (x,intervalHomeo 1)) = _
  rw [intervalHomeo_one,productHomeo_symm_endPt,rz_comp_apply]
  change rz (SSet.ι₁ ≫ regularContractionPrism G hmul) x = _
  rw [regularContractionPrism_one]
  simp [rz]

end StableAdams.LocalizedTwoSphere.PositiveBar
