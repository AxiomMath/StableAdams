module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences out of simply connected spaces

A cubical weak homotopy equivalence out of a simply connected space has simply connected target
(`simplyConnectedSpace_of_weq`).
-/

open TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

/-- A weak equivalence out of a simply connected space has simply connected target. -/
theorem simplyConnectedSpace_of_weq {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] (g : C(A, B)) (hg : IsCubicalWeakEquivalence g) :
    SimplyConnectedSpace B := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hpc : PathConnectedSpace B :=
    ⟨⟨g a₀⟩, fun b b' => by
      obtain ⟨a, ha⟩ := hg.1 b
      obtain ⟨a', ha'⟩ := hg.1 b'
      exact ha.symm.trans (((PathConnectedSpace.joined a a').map g.continuous).trans ha')⟩
  have : Subsingleton (HomotopyGroup (Fin 1) A a₀) :=
    SphereDegreeGen.subsingleton_pi1_of_simplyConnected a₀
  have h1 : Subsingleton (HomotopyGroup (Fin 1) B (g a₀)) :=
    subsingleton_of_surjective (hg.2.2 1 a₀).2
  exact SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun b =>
    PostnikovFibers.subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined (g a₀) b) 1 h1

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
