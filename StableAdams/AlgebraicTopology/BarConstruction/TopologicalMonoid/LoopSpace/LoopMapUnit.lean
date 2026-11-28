module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.LoopMap
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.ArithmeticFractureSquare.SingRealHomotopy StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  [UCompactlyGeneratedSpace.{u} G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

def parameterUnitVertex : (parameterCategory G).singNerve _⦋0⦌ :=
  (parameterCategory G).singBase (1 : G) _

def unitCylinder : (Δ[1] : SSet.{u}) ⟶ (parameterCategory G).singNerve ⊗ Δ[1] :=
  lift (SSet.const (parameterUnitVertex G)) (𝟙 _)

theorem unitCylinder_prism :
    unitCylinder G ≫ positivePrism G hmul = SSet.const (positiveBaseVertex G hmul) := by
  ext Δ α
  change (positivePrism G hmul).app Δ ((parameterCategory G).singBase (1 : G) Δ,α) =
    (barCategory G hmul).singBase PUnit.unit Δ
  exact positivePrism_unit G hmul Δ α

theorem unitCylinder_realization (v : |(Δ[1] : SSet.{u})|) :
    (productHomeoOfCompact _ Δ[1]).symm (vertex (parameterUnitVertex G),v) =
      rz (unitCylinder G) v := by
  apply (productHomeoOfCompact _ Δ[1]).injective
  rw [Homeomorph.apply_symm_apply]
  change (vertex (parameterUnitVertex G),v) = coordEquiv _ _ (rz (unitCylinder G) v)
  rw [coordEquiv_apply]
  unfold coord
  apply Prod.ext
  · change vertex (parameterUnitVertex G) =
      rz (fst _ _) (rz (unitCylinder G) v)
    rw [rz_comp_apply]
    change vertex (parameterUnitVertex G) =
      rz (lift (SSet.const (parameterUnitVertex G)) (𝟙 _) ≫ fst _ _) v
    rw [lift_fst,const_eq_comp,← rz_comp_apply]
    exact (realized_vertex_const _ _).symm
  · change v = rz (snd _ _) (rz (unitCylinder G) v)
    rw [rz_comp_apply]
    change v = rz (lift (SSet.const (parameterUnitVertex G)) (𝟙 _) ≫ snd _ _) v
    rw [lift_snd]
    simp [rz]

theorem positiveLoop_unit :
    positiveLoop G hmul (vertex (parameterUnitVertex G)) =
      Path.refl (positiveBasepoint G hmul) := by
  apply Path.ext
  funext t
  change rz (positivePrism G hmul) ((productHomeoOfCompact _ Δ[1]).symm
    (vertex (parameterUnitVertex G),intervalHomeo t)) = positiveBasepoint G hmul
  rw [unitCylinder_realization,rz_comp_apply,unitCylinder_prism,
    const_eq_comp,← rz_comp_apply]
  exact realized_vertex_const _ _

def singularUnitVertex : (TopCat.toSSet.obj (TopCat.of G)) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of G) _).symm (ContinuousMap.const _ 1)

theorem parameterIso_unit :
    (parameterIso G).inv.app _ (singularUnitVertex G) = parameterUnitVertex G := rfl

theorem singularPositiveLoop_unit :
    singularPositiveLoop G hmul (vertex (singularUnitVertex G)) =
      Path.refl (positiveBasepoint G hmul) := by
  change positiveLoop G hmul (rz (parameterIso G).inv (vertex (singularUnitVertex G))) = _
  rw [← vertex_naturality,parameterIso_unit,positiveLoop_unit]

end StableAdams.LocalizedTwoSphere.PositiveBar
