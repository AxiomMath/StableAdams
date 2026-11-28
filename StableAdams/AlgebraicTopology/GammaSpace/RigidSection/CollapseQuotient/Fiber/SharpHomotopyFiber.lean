module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

abbrev strictToHofib {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (b : B) : C(fiber p b, hofib p b) :=
  fiberMap (mappingPathConst p) (rfl : (endpointMap p).comp _ = p) b

variable {E B : SSet.{u}} (p : E ⟶ B) (y : B _⦋0⦌)

theorem realized_vertex_const (t : |(Δ[0] : SSet.{u})|) :
    SSet.toTop.map (SSet.const y : Δ[0] ⟶ B) t = RealizationPiZero.vertex y := by
  have ht : t = RealizationPiZero.vertex (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) := Subsingleton.elim _ _
  rw [ht, ← RealizationPiZero.vertex_naturality]
  change RealizationPiZero.vertex (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.op_id, Functor.map_id_apply]

def vertexHomotopyPullbackHomeo :
    hPb (rz (SSet.const y : Δ[0] ⟶ B)) (rz p) ≃ₜ
      hofib (rz p) (RealizationPiZero.vertex y) where
  toFun z := ⟨z.1.2, z.2.symm.trans (realized_vertex_const y z.1.1)⟩
  invFun z := ⟨(default, z.1), (realized_vertex_const y default).trans z.2.symm⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv z := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem sharp_vertex_strictToHofib (hp : IsSharp p) :
    IsWeakHomotopyEquivalence (strictToHofib (rz p) (RealizationPiZero.vertex y)) := by
  have hc := isHomotopyCartesian_of_isPullback_of_isSharp (PuncturedCellRetraction.isPullback_fibre p y) hp
  have hr := (isHomotopyCartesian_iff_realized
    (SSet.stdSimplex.isTerminalObj₀.from (KanQuillen.fibre p y : SSet.{u}))
    p (KanQuillen.fibre p y).ι (SSet.const y) (PuncturedCellRetraction.isPullback_fibre p y).w.symm).1 hc
  refine isWeak_of_homeo_square (Serre.QuillenFibre.fibreHomeo p y)
    (vertexHomotopyPullbackHomeo p y)
    (φ := ordComparison
      (rz (SSet.stdSimplex.isTerminalObj₀.from (KanQuillen.fibre p y : SSet.{u})))
      (rz p) (rz (KanQuillen.fibre p y).ι) (rz (SSet.const y))
      (rz_w _ _ _ _ (PuncturedCellRetraction.isPullback_fibre p y).w.symm)) ?_ hr
  intro x
  rfl

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
