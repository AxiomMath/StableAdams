module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.RightTranslation
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.FiberProjection.VertexFiber
public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.EdgePrism
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.FiberProjection.CoefficientForgettingSquare
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Topology Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KB
open StableAdams.SectionedFibrationClassification.CBar.KCorr StableAdams.GammaSpaceHomotopyTheory.KanQuillen

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

def diagonalRegular : KRightAction (G × PUnit.{u+1}) G where
  act x g := (x.1 * g,PUnit.unit)
  act_one x := by simp
  act_mul x g h := by simp only [mul_assoc]
  continuous_mul := hmul
  continuous_act := by
    have hpair : Continuous (fun p : KSpace ((G × PUnit.{u+1}) × G) =>
        (show KSpace (G × G) from (p.1.1,p.2))) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
        (KSpace ((G × PUnit.{u+1}) × G)) (G × G) _).1
        ((continuous_fst.comp (continuous_fst.comp continuous_kspace_val)).prodMk
          (continuous_snd.comp continuous_kspace_val))
    exact (hmul.comp hpair).prodMk continuous_const

theorem diagonalRegular_action (p : G × PUnit.{u+1}) (g : G) :
    (diagonalRegular G hmul).act p g =
      ((rightRegular hmul).act p.1 g,(pointRight G hmul).act p.2 g) := rfl

abbrev regularTotal := ((diagonalRegular G hmul).twoSidedCat (pointAction G)).singNerve
abbrev regularBase := ((pointRight G hmul).twoSidedCat (pointAction G)).singNerve

def regularProjection : regularTotal G hmul ⟶ regularBase G hmul :=
  (kExtraProj (β := pointAction G) (diagonalRegular_action G hmul)).functor.singNerveMap

theorem regular_kact (g : G) :
    kactC (αF := rightRegular hmul) g = rightMultiply hmul g := rfl

def regularVertex : (regularBase G hmul) _⦋0⦌ :=
  vtx (α₀ := pointRight G hmul) (β := pointAction G) (PUnit.unit,PUnit.unit)

def regularFibreLift : TopCat.toSSet.obj (TopCat.of (KSpace G)) ⟶
    (fibre (regularProjection G hmul) (regularVertex G hmul) : SSet.{u}) :=
  vfibLift (β := pointAction G) (diagonalRegular_action G hmul) (PUnit.unit,PUnit.unit)

theorem regularFibreLift_isIso : IsIso (regularFibreLift G hmul) :=
  isIso_vfibLift (β := pointAction G) (diagonalRegular_action G hmul) (PUnit.unit,PUnit.unit)

def regularFibreIso : TopCat.toSSet.obj (TopCat.of (KSpace G)) ≅
    (fibre (regularProjection G hmul) (regularVertex G hmul) : SSet.{u}) :=
  letI := regularFibreLift_isIso G hmul
  asIso (regularFibreLift G hmul)

theorem regularProjection_sharp
    (hG : ∀ g : G, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (rightMultiply hmul g)) :
    StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.IsSharp (regularProjection G hmul) := by
  apply kisSharp_singNerveMap_extraProj (diagonalRegular_action G hmul)
  intro g
  exact hG g

end StableAdams.LocalizedTwoSphere.PositiveBar
