module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.SelfMapDescent
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.RankOneFiberDegree StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "X" p => singularLocalTwoSphere p
local notation "F" p => rankOneFactors (X p) rankOne

variable (p : ℕ) [Fact p.Prime] {q : ℕ}
variable (g : C(simplexParameter q, SM (X p) 1)) (v : ⦋0⦌ ⟶ ⦋q⦌)

def literalUnaryFrameAtVertex : C((F p).Y 0, (F p).Y 0) :=
  let a := g (stdSimplex.map v.toOrderHom default)
  ⟨sv a, continuous_sv a⟩

theorem literalUnaryFrameAtVertex_base :
    literalUnaryFrameAtVertex p g v ((F p).y₀ 0) = (F p).y₀ 0 :=
  sv_base (g (stdSimplex.map v.toOrderHom default))

theorem nativeUnaryFrameSpecifiedSquare (j : Fin 1) (l : C((F p).Y j, (F p).Y j))
    (hl : l ((F p).y₀ j) = (F p).y₀ j) :
    (obPF p).map (asCofSpectrumMap (nativeUnaryFrameSimpMap p j l hl)) ≫
      (specifiedComparison p (nativeUnarySpecifiedModel p j)).hom =
    (derivedModelIso p (nativeUnarySpecifiedModel p j)).hom ≫
      (sigmaP p).map (nativeUnaryFrameDescent p j l hl) ≫
      (originalEtaIso p).inv ≫ (theta2 p).hom := by
  let e := (derivedModelIso p (nativeUnarySpecifiedModel p j)).hom
  let f := (sigmaP p).map (nativeUnaryFrameTopMap p j l hl)
  let g' := (sigmaP p).map (nativeUnaryFrameDescent p j l hl)
  let t := (originalEtaIso p).inv ≫ (theta2 p).hom
  change f ≫ e ≫ t = e ≫ g' ≫ t
  have h : f ≫ e = e ≫ g' := nativeUnaryFrameDescentSquare p j l hl
  exact (Category.assoc f e t).symm.trans
    ((congrArg (· ≫ t) h).trans (Category.assoc e g' t))

end StableAdams.EvenPicardSpectrum.MayRectification
