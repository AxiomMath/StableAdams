module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.ListTensor
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.FiniteOrderedSmash
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.WordPoint
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.OrderedTreeTensor
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedSmashFibration
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection
variable (X : SmashPow.PtSSet.{u})

theorem sigma_castPt_rank {i j : ℕ} (h : i = j)
    (e : (⟨RV X i, rpt X i⟩ : PSpace.{u}) = ⟨RV X j, rpt X j⟩)
    (x : RV X i) : (⟨j, castPt e x⟩ : GV X) = ⟨i, x⟩ := by
  subst j
  rfl

theorem listTensor_congr_sigma {α : Type*} (I J : α → ℕ)
    (v : ∀ a, RV X (I a)) (w : ∀ a, RV X (J a))
    (h : ∀ a, (⟨I a, v a⟩ : GV X) = ⟨J a, w a⟩) :
    ∀ l, listTensor X I v l = listTensor X J w l
  | [] => rfl
  | a :: l => congrArg₂ (tensorV X) (h a) (listTensor_congr_sigma I J v w h l)

theorem orderedRankTuple_sigma {A : Type} [Fintype A] [LinearOrder A] [Nonempty A]
    (I : A → ℕ) (hI : ∀ a, 0 < I a) (v : ∀ a, RV X (I a))
    (i : Fin (Fintype.card A - 1 + 1)) :
    (⟨orderedGrades I i + 1, orderedRankTuple X I hI v i⟩ : GV X) =
      ⟨I (positiveOrder (A := A) i), v (positiveOrder (A := A) i)⟩ :=
  sigma_castPt_rank X (orderedGrade_eq I hI i).symm _ _

theorem positiveOrder_ofFn {A : Type} [Fintype A] [LinearOrder A] [Nonempty A] :
    List.ofFn (positiveOrder (A := A)) = Finset.univ.sort (· ≤ ·) := by
  apply (positiveOrder (A := A)).strictMono.sortedLT_ofFn.eq_of_mem_iff
    (Finset.univ.sortedLT_sort)
  intro a
  simp only [List.mem_ofFn, Finset.mem_sort, Finset.mem_univ, iff_true]
  exact (positiveOrder (A := A)).surjective a

theorem finiteOrderedTensor_list {A : Type} [Fintype A] [LinearOrder A] [Nonempty A]
    (I : A → ℕ) (hI : ∀ a, 0 < I a) (v : ∀ a, RV X (I a)) :
    (⟨∑ a, I a, finiteOrderedTensor X I hI v⟩ : GV X) =
      listTensor X I v (Finset.univ.sort (· ≤ ·)) := by
  unfold finiteOrderedTensor
  rw [sigma_rankCast, sigma_rankCast, ordered_tensor_list]
  calc
    _ = listTensor X (fun i ↦ I (positiveOrder (A := A) i))
        (fun i ↦ v (positiveOrder (A := A) i)) (List.ofFn id) :=
      listTensor_congr_sigma X _ _ _ _ (orderedRankTuple_sigma X I hI v) _
    _ = listTensor X I v (List.ofFn (positiveOrder (A := A))) := by
      change listTensor X (fun i ↦ I (positiveOrder (A := A) i))
          (fun i ↦ v (positiveOrder (A := A) i))
          (List.ofFn (fun i : Fin (Fintype.card A - 1 + 1) ↦ i)) =
        listTensor X I v (List.ofFn (fun i ↦ positiveOrder (A := A) i))
      rw [List.ofFn_comp' (fun i : Fin (Fintype.card A - 1 + 1) ↦ i)
        (positiveOrder (A := A))]
      exact (listTensor_map X I v (positiveOrder (A := A)) _).symm
    _ = _ := congrArg (listTensor X I v) positiveOrder_ofFn

end StableAdams.PrincipalizationUnitCorrection
