module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.SphereGenerator.Representative
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.LevelSuspensionMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SphereSpectrumGenerator
open PtSSet Spectrum StableAdams.LevelToStableHomotopyGroup
  StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison

theorem positive_one_step (E : Spectrum.{u}) (n d : ℕ)
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    (suspension E).suspMap n (d + 1) ⟦positiveSuspension E n a⟧ =
      Inv.inv (α := HomotopyGroup (Fin (d + 2))
        (|toSSet.obj ((suspension E).E (n + 1))|) ((suspension E).rb (n + 1)))
        ⟦positiveSuspension E (n + 1) (E.suspLoop n d a)⟧ := by
  change ⟦(suspension E).suspLoop n (d + 1) (positiveSuspension E n a)⟧ = _
  rw [positive_structure_transpose]
  exact transposeLoop_inv (Fin.castSucc_lt_last (Fin.last d)).ne _

theorem twoSusp_positive_zero (E : Spectrum.{u})
    (a : Ω^ (Fin 0) (|toSSet.obj (E.E 0)|) (E.rb 0)) :
    twoSusp (suspension E) 0 1 ⟦positiveSuspension E 0 a⟧ =
      (⟦positiveSuspension E 2 (E.suspLoop 1 1 (E.suspLoop 0 0 a))⟧ :
        HomotopyGroup (Fin 3) _ _) := by
  unfold twoSusp
  simp only [Function.comp_apply]
  rw [positive_one_step]
  rw [← positiveSuspHom_apply (suspension E) 1 1, map_inv, positiveSuspHom_apply,
    positive_one_step, inv_inv]

def vertexIter (n : ℕ) :
    Ω^ (Fin n) (|toSSet.obj (StableAdams.FreeSequentialSpectra.sphere.{u}.E n)|)
      (StableAdams.FreeSequentialSpectra.sphere.rb n) := match n with
  | 0 => vertexCube
  | n + 1 => StableAdams.FreeSequentialSpectra.sphere.suspLoop n n (vertexIter n)

theorem vertexIter_append (n : ℕ) (x : I^ (Fin (n + 1))) :
    vertexIter.{u} (n + 1) x =
      StableAdams.FreeSequentialSpectra.sphere.realStruct n
        (vertexIter n (Fin.init x), x (Fin.last n)) := rfl

end StableAdams.SphereSpectrumGenerator
