module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.ListTensor
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.OrderedTree
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.WordPoint
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedSmashFibration
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection
variable (X : SmashPow.PtSSet.{u})

theorem sigma_rankCast {i j : ℕ} (h : i = j) (x : RV X i) :
    (⟨j, GradeTree.rankCast X h x⟩ : GV X) = ⟨i, x⟩ := by
  subst h
  rfl

theorem listTensor_ofFn_succ {n : ℕ} (I : Fin (n + 1) → ℕ)
    (v : ∀ i, RV X (I i)) :
    listTensor X I v (List.ofFn id) =
      tensorV X
        (listTensor X (fun i : Fin n ↦ I i.castSucc)
          (fun i ↦ v i.castSucc) (List.ofFn id))
        ⟨I (Fin.last n), v (Fin.last n)⟩ := by
  rw [List.ofFn_succ', List.concat_eq_append, listTensor_append, listTensor_singleton]
  congr 1
  dsimp only [id]
  change listTensor X I v (List.ofFn (fun i : Fin n ↦ i.castSucc)) =
    listTensor X (fun i : Fin n ↦ I i.castSucc) (fun i ↦ v i.castSucc)
      (List.ofFn (fun i : Fin n ↦ i))
  rw [List.ofFn_comp' (fun i : Fin n ↦ i) Fin.castSucc]
  exact listTensor_map X I v Fin.castSucc _

theorem ordered_tensor_list :
    ∀ (k : ℕ) (f : Fin (k + 1) → ℕ) (v : ∀ i, RV X (f i + 1)),
      (⟨(GradeTree.ordered k f).rank,
        GradeTree.tensor X (GradeTree.ordered k f)
          (fun j ↦ castPt (GradeTree.ordered_family X k f j).symm
            (v (GradeTree.orderedIndex X k f j)))⟩ : GV X) =
      listTensor X (fun i ↦ f i + 1) v (List.ofFn id)
  | 0, f, v => by
    simpa [List.ofFn_succ, List.ofFn_zero, GradeTree.ordered,
      GradeTree.orderedIndex, GradeTree.ordered_family, GradeTree.tensor,
      GradeTree.rank, castPt] using
      (listTensor_singleton X (fun i : Fin 1 ↦ f i + 1) v 0).symm
  | k + 1, f, v => by
    rw [listTensor_ofFn_succ]
    change tensorV X
      (⟨(GradeTree.ordered k (Fin.init f)).rank,
        GradeTree.tensor X (GradeTree.ordered k (Fin.init f))
          (fun j ↦ castPt (GradeTree.ordered_family X k (Fin.init f) j).symm
            (v (GradeTree.orderedIndex X k (Fin.init f) j).castSucc))⟩ : GV X)
      ⟨f (Fin.last (k + 1)) + 1, v (Fin.last (k + 1))⟩ = _
    rw [ordered_tensor_list k (Fin.init f) (fun i ↦ v i.castSucc)]
    rfl

end StableAdams.PrincipalizationUnitCorrection
