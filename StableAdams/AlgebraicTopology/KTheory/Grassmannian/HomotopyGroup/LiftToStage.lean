module

public import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.StageInclusion
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToGrassmannian
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare
open scoped Topology.Homotopy
noncomputable section
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- Every positive-dimensional based homotopy class lifts to a single finite
stage, including the strict basepoint identification used in the induced map. -/
theorem grassmannianPi_lift_to_stage (n j : ℕ) [NeZero j] (x : Ginf n)
    (c : HomotopyGroup (Fin j) (Ginf n) x) : ∃ (N : ℕ) (P : Grass n N) (hP : stgG n N P = x)
      (d : HomotopyGroup (Fin j) (Grass n N) P), HomotopyGroup.map (grassStage n N) hP d = c := by
  induction c using Quotient.inductionOn with | h γ => ?_
  obtain ⟨N,g,hg⟩ := exists_liftG_of_compact γ.1
  let z : Fin j → unitInterval := fun _ => 0
  have hb := (hg z).trans (γ.2 z ⟨0,Or.inl rfl⟩)
  let d : Ω^ (Fin j) (Grass n N) (g z) :=
    ⟨g,fun t ht => stgG_injective n N (((hg t).trans (γ.2 t ht)).trans hb.symm)⟩
  exact ⟨N,g z,hb,⟦d⟧,congrArg Quotient.mk'' (GenLoop.ext _ _ hg)⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
