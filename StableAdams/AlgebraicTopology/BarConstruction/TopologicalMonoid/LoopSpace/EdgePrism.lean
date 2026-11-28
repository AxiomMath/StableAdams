module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.MonoidBarContraction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  [UCompactlyGeneratedSpace.{u} G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

def pointRight : KRightAction PUnit.{u+1} G where
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  continuous_mul := hmul
  continuous_act := continuous_const

abbrev barCategory := (pointRight G hmul).actionCat
abbrev singularBar := (barCategory G hmul).singNerve
abbrev parameterCategory := discCat G inferInstance

def constantFunctor : KArrowFunctor (parameterCategory G) (barCategory G hmul) where
  obMap _ := PUnit.unit
  morMap _ := (PUnit.unit,1)
  continuous_obMap := continuous_const
  continuous_morMap := continuous_const
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := by
    change (PUnit.unit,1) = (PUnit.unit, (1 : G) * 1)
    rw [one_mul]

def positiveTransformation :
    KArrowFunctor.ContNatTrans (constantFunctor G hmul) (constantFunctor G hmul) where
  app g := (PUnit.unit,g)
  continuous_app := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff G (PUnit.{u+1} × G) _).1
    (continuous_const.prodMk continuous_id)
  src_app _ := rfl
  tgt_app _ := rfl
  naturality g := by
    change (PUnit.unit, (1 : G) * (show G from g)) = (PUnit.unit,(show G from g) * (1 : G))
    rw [one_mul,mul_one]

def positivePrism : (parameterCategory G).singNerve ⊗ Δ[1] ⟶ singularBar G hmul :=
  (positiveTransformation G hmul).homotopyMap

theorem positivePrism_zero :
    SSet.ι₀ ≫ positivePrism G hmul = (constantFunctor G hmul).singNerveMap :=
  (positiveTransformation G hmul).homotopyMap_ι₀

theorem positivePrism_one :
    SSet.ι₁ ≫ positivePrism G hmul = (constantFunctor G hmul).singNerveMap :=
  (positiveTransformation G hmul).homotopyMap_ι₁

theorem positivePrism_unit (Δ : SimplexCategoryᵒᵖ) (a : Δ[1].obj Δ) :
    (positivePrism G hmul).app Δ ((parameterCategory G).singBase (1 : G) Δ,a) =
      (barCategory G hmul).singBase PUnit.unit Δ :=
  (positiveTransformation G hmul).homotopyMap_base rfl rfl rfl Δ a

theorem positive_edge_label (g : G) :
    ((positiveTransformation G hmul).app g : PUnit.{u+1} × G).2 = g := rfl

def parameterIso :
    (parameterCategory G).singNerve ≅ TopCat.toSSet.obj (TopCat.of G) :=
  discCat.singIso inferInstance

end StableAdams.LocalizedTwoSphere.PositiveBar
