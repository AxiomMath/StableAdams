module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.LabelSuspension
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "X" p => singularLocalTwoSphere p
local notation "F" p => rankOneFactors (X p) rankOne

variable (p : ℕ) [Fact p.Prime] (g : GK (F p)) (h : rankOne.val (Fin.succ 0) = 1)

theorem literalF4Label_eq_selectedFrame :
    literalFrameOfUnaryLabel p (mayF4RankOneLabel (X p) rankOne g h) = toCM (gt g 0) := by
  apply ContinuousMap.ext
  intro z
  change sv (mayF4RankOneLabel (X p) rankOne g h) z = gt g 0 z
  have he : h = (rfl : rankOne.val (Fin.succ 0) = 1) := Subsingleton.elim _ _
  rw [he]
  change sv (labOf (X p) rankOne g ⟨(0 : Fin 1).succ, Fin.succ_ne_zero 0⟩) z = gt g 0 z
  rw [labOf_apply]
  exact sv_ofGK (F p) g 0 z

private theorem nativeUnaryFrameDescent_congr {j : Fin 1}
    {l l' : C((F p).Y j, (F p).Y j)}
    (hl : l ((F p).y₀ j) = (F p).y₀ j) (hl' : l' ((F p).y₀ j) = (F p).y₀ j)
    (he : l = l') :
    nativeUnaryFrameDescent p j l hl = nativeUnaryFrameDescent p j l' hl' := by
  subst l'
  rfl

theorem nativeRankOneSuspendedLabel_selectedFrame_specifiedSquare :
    (obPF p).map (nativeRankOneSuspendedLabel (X p) (mayF4RankOneLabel (X p) rankOne g h)) ≫
      (specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom =
    (derivedModelIso p (nativeUnarySpecifiedModel p 0)).hom ≫
      (sigmaP p).map (nativeUnaryFrameDescent p 0 (toCM (gt g 0)) (gt_y₀ g 0)) ≫
      (originalEtaIso p).inv ≫ (theta2 p).hom := by
  let a := mayF4RankOneLabel (X p) rankOne g h
  have hD : nativeUnaryFrameDescent p 0 (literalFrameOfUnaryLabel p a)
        (literalUnaryFrameAtVertex_base p _ _) =
      nativeUnaryFrameDescent p 0 (toCM (gt g 0)) (gt_y₀ g 0) :=
    nativeUnaryFrameDescent_congr p _ _ (literalF4Label_eq_selectedFrame p g h)
  exact (nativeRankOneSuspendedLabel_specifiedSquare p a).trans (congrArg
    (fun b : localizedSphere p ⟶ localizedSphere p ↦
      (derivedModelIso p (nativeUnarySpecifiedModel p 0)).hom ≫
        (sigmaP p).map b ≫ (originalEtaIso p).inv ≫ (theta2 p).hom) hD)

end StableAdams.EvenPicardSpectrum.MayRectification
