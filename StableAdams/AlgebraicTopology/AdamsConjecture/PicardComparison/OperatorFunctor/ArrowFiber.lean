module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.ZeroSphere
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

def powerSlotSpectrumCotensorIso (q n : ℕ) :
    powerSlotSpectrum X q n ≅
      asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) n)) := by
  cases n with
  | zero =>
    exact symmetricSuspensionUnit ≪≫ symmetricSuspension.mapIso
      ((asIso pointwiseUnitMap).symm ≪≫
        StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed.mapIso (unitCotensorIso q).symm)
  | succ n => exact Iso.refl _

def powerSlotSpectrumTensorIso {ι : Type} (q : ℕ) (rank : ι → ℕ) :
    (l : List ι) → tensorFam (fun i ↦ powerSlotSpectrum X q (rank i)) l ≅
      orderedSpectrum (((l.map rank).map (maySingularPower (smallPointed X))).map
        (ptCotensor (Δ[q] : SSet.{0}))) :=
  List.rec (motive := fun l ↦ tensorFam (fun i ↦ powerSlotSpectrum X q (rank i)) l ≅
    orderedSpectrum (((l.map rank).map (maySingularPower (smallPointed X))).map
      (ptCotensor (Δ[q] : SSet.{0}))))
    (Iso.refl _) (fun i _ ih ↦ tensorIso (powerSlotSpectrumCotensorIso X q (rank i)) ih)

theorem mayOperatorBarFiberRank_target {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    (mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j).sum =
      (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ :=
  (mayOperatorBarFiberRanks_sum X s (θ.toOrderHom 0) j).trans
    ((mu_single' ⟨j.succ, Fin.succ_ne_zero j⟩).trans
      (congrArg (fun g : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec _ ↦ g.1 j.succ) (mayOperatorBarGrade_restrict X θ s).symm))

def mayOperatorBarRetaggedArrow {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    (push d.down.1 d.down.2).obj (mayOperatorBarTuple X s) ⟶
      mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s) := by
  intro d j
  let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
  let T := mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)
  let m := (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ
  exact (powerSlotSpectrumTensorIso X q (fun k ↦ (mayOperatorBarGrade X s).1 k.succ) l).hom ≫
    mayOperatorBarFiberArrow X θ s j ≫
    eqToHom (congrArg (fun n ↦ asCofSpectrum
      (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n)))
      (mayOperatorBarFiberRank_target X θ s j)) ≫
    (powerSlotSpectrumCotensorIso X r m).inv ≫ (sgl T.X j).inv

end StableAdams.EvenPicardSpectrum.MayRectification
