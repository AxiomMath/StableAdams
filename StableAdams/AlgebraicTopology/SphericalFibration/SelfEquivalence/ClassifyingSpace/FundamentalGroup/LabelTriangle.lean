module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelEdge
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.ContData
noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev A := selfEqRankMonoidAction X k
private abbrev B := (A X k).actionCat.singNerve
private def simplex {n : ℕ} (v : Fin n → M X k) : (B X k) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv ((A X k).actionCat.internalNerve.obj (op ⦋n⦌)) _).symm
    (ContinuousMap.const _ ((A X k).toLevel (PUnit.unit,v)))

def selfEqRankMonoidLabelTriangle (f g : M X k) : (B X k) _⦋2⦌ :=
  simplex X k ![f,g]

private theorem simplex_one (f : M X k) :
    simplex X k (fun _ : Fin 1 => f) = SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k f) := by
  apply (TopCat.toSSetObjEquiv ((A X k).actionCat.internalNerve.obj (op ⦋1⦌)) _).injective
  apply ContinuousMap.ext
  intro w
  apply ((A X k).levelHomeomorph 1).injective
  refine Prod.ext (Subsingleton.elim _ _) ?_
  funext i
  fin_cases i
  rfl

theorem selfEqRankMonoidLabelTriangle_faces (f g : M X k) :
    let t := selfEqRankMonoidLabelTriangle X k f g
    (B X k).δ 2 t = SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k f) ∧
    (B X k).δ 1 t = SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k (f*g)) ∧
    (B X k).δ 0 t = SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k g) := by
  simp only [← simplex_one]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply (TopCat.toSSetObjEquiv ((A X k).actionCat.internalNerve.obj (op ⦋1⦌)) _).injective
    apply ContinuousMap.ext
    intro w
    apply ((A X k).levelHomeomorph 1).injective
    refine Prod.ext (Subsingleton.elim _ _) ?_
    funext i
    fin_cases i
  all_goals
    let L := (A X k).toLevel (PUnit.unit, ![f,g])
    let label {i j : Fin 3} (a : (L.obj i ⟶ L.obj j)) : M X k :=
      (show PUnit × M X k from (a : ArrowCat.Hom _ _ _).val).2
  · change label (L.map' 0 1) = _
    exact (congrArg Prod.snd ((A X k).toLevel_map'_succ (PUnit.unit, ![f,g]) 0)).trans
      (congrArg Prod.snd ((A X k).toLevel_map'_succ (PUnit.unit, fun _ : Fin 1 => f) 0)).symm
  · change label (L.map' 0 2) = _
    rw [L.map'_comp 0 1 2]
    change label (L.map' 0 1) * label (L.map' 1 2) = _
    exact (congrArg₂ (· * ·) (congrArg Prod.snd ((A X k).toLevel_map'_succ (PUnit.unit, ![f,g]) 0))
      (congrArg Prod.snd ((A X k).toLevel_map'_succ (PUnit.unit, ![f,g]) 1))).trans
      (congrArg Prod.snd ((A X k).toLevel_map'_succ (PUnit.unit, fun _ : Fin 1 => f*g) 0)).symm
  · change label (L.map' 1 2) = _
    exact (congrArg Prod.snd ((A X k).toLevel_map'_succ (PUnit.unit, ![f,g]) 1)).trans
      (congrArg Prod.snd ((A X k).toLevel_map'_succ (PUnit.unit, fun _ : Fin 1 => g) 0)).symm

end StableAdams.EvenPicardSpectrum
