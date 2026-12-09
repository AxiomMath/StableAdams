module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClass
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.LoopHomotopyInvariance
import StableAdams.Topology.Homotopy.MappingTorus.PositiveLoopTransport
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

namespace StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

open Path.Homotopic.Quotient in
theorem torusLoop_changeVertex {X : Type*} [TopologicalSpace X] (action : C(X, X))
    {x y : X} (path : Path x y) (closing : Path (action x) x) :
    (ClosedMappingTorus.loop action y
      ((path.map action.continuous).symm.trans (closing.trans path))).Homotopic
      ((path.map (ClosedMappingTorus.vertex action).continuous).symm.trans
        ((ClosedMappingTorus.loop action x closing).trans
          (path.map (ClosedMappingTorus.vertex action).continuous))) := by
  apply eq.mp
  let vertex := ClosedMappingTorus.vertex action
  let P := mk (path.map vertex.continuous)
  let Q := mk ((path.map action.continuous).map vertex.continuous)
  let Hx := mk (ClosedMappingTorus.intervalPath action x)
  let Hy := mk (ClosedMappingTorus.intervalPath action y)
  let Cx := mk (closing.map vertex.continuous)
  have naturality : trans P Hy = trans Hx Q :=
    eq.mpr (ClosedMappingTorus.intervalPath_natural action path)
  simp only [ClosedMappingTorus.loop, Path.map_trans, Path.map_symm]
  change trans Hy (trans (symm Q) (trans Cx P)) =
    trans (symm P) (trans (trans Hx Cx) P)
  calc
    _ = trans (symm P) (trans (trans P Hy) (trans (symm Q) (trans Cx P))) := by
      rw [trans_assoc P, ← trans_assoc (symm P), symm_trans, refl_trans]
    _ = _ := by rw [naturality, trans_assoc Hx, ← trans_assoc Q, trans_symm,
      refl_trans, trans_assoc Hx]

theorem torusClass_changeVertex {row : GammaSpace.{1}} (action : row ⟶ row)
    {x y : realizedZero (row.nabla : Spectrum.{1})} (path : Path x y)
    (closing : Path (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map
      ((GammaSpace.nablaMap action).f 0)) x) x) :
    ∃ transported, torusClass action y transported = torusClass action x closing := by
  let act := ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap action).f 0))
  refine ⟨(path.map act.continuous).symm.trans (closing.trans path), ?_⟩
  unfold torusClass
  apply congrArg
  let comparison := ClosedMappingTorus.spectrumCompare (GammaSpace.nablaMap action)
  have hom := (torusLoop_changeVertex act path closing).map comparison
  rw [Path.map_trans, Path.map_trans, Path.map_symm] at hom
  exact (stableTrace_eq_of_loopHomotopic _ hom).trans (stableTrace_conjugate _ _ _)

end StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
