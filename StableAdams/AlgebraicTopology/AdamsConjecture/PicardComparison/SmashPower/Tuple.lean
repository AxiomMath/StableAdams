module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.FoldEvaluation
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSum
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointActionProduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

def packedTensor (A : ι → PtSSet.{0}) (U : SimplexCategoryᵒᵖ) (x : ∀ i, (A i).obj U) (b : Bool) :
    (l : List ι) → (orderedTensor (l.map A)).obj U :=
  List.rec (motive := fun l ↦ (orderedTensor (l.map A)).obj U) (⟨b⟩ : ULift.{0} Bool)
    (fun i _ t ↦ PointedSmash.mk (x i) t)

theorem packedTensor_congr (A : ι → PtSSet.{0}) (U : SimplexCategoryᵒᵖ) {x y : ∀ i, (A i).obj U}
    (b : Bool) (l : List ι) (h : ∀ i ∈ l, x i = y i) :
    packedTensor A U x b l = packedTensor A U y b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg₂ PointedSmash.mk (h i List.mem_cons_self)
      (ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)))

theorem packedTensor_false (A : ι → PtSSet.{0}) (U : SimplexCategoryᵒᵖ)
    (x : ∀ i, (A i).obj U) (l : List ι) :
    packedTensor A U x false l = ((orderedTensor (l.map A)).obj U).point := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (congrArg (PointedSmash.mk (x i)) ih).trans (PointedSmash.mk_point_right _)

theorem packedTensor_surjective (A : ι → PtSSet.{0}) (U : SimplexCategoryᵒᵖ)
    (l : List ι) (hl : l.Nodup) (v : (orderedTensor (l.map A)).obj U) :
    ∃ x : ∀ i, (A i).obj U, ∃ b : Bool, packedTensor A U x b l = v := by
  classical
  induction l with
  | nil => exact ⟨fun i ↦ ((A i).obj U).point, (show ULift.{0} Bool from v).down, rfl⟩
  | cons i l ih =>
    obtain ⟨a, z, rfl⟩ := PointedSmash.mk_surjective v
    have hn := List.nodup_cons.mp hl
    obtain ⟨u, b, hu⟩ := ih hn.2 z
    let v : ∀ j, (A j).obj U := fun j ↦ if h : i = j then h ▸ a else u j
    have hv : v i = a := by simp only [v, dite_eq_left rfl]
    have h := packedTensor_congr A U (x := v) (y := u) b l
      (fun j hj ↦ by
        have hne : i ≠ j := fun e ↦ hn.1 (e.symm ▸ hj)
        simp only [v, dite_eq_right hne])
    exact ⟨v, b, congrArg₂ PointedSmash.mk hv (h.trans hu)⟩

def packedPowerValue (Y : PtSSet.{0}) (r : ι → ℕ) (x : ∀ i, nativePowerValue Y (r i)) (b : Bool) :
    (l : List ι) → nativePowerValue Y (l.map r).sum :=
  List.rec (motive := fun l ↦ nativePowerValue Y (l.map r).sum) b
    (fun i _ t ↦ nativePowerProduct Y (x i) t)

theorem maySingularPower_map_map (Y : PtSSet.{0}) (r : ι → ℕ) (l : List ι) :
    (l.map r).map (maySingularPower Y) = l.map (fun i ↦ maySingularPower Y (r i)) := by
  simp only [List.map_map, Function.comp_def]

theorem orderedTensor_cons_cast_mk (A : PtSSet.{0}) {l r : List PtSSet.{0}} (h : l = r)
    (U : SimplexCategoryᵒᵖ) (a : A.obj U) (x : (orderedTensor l).obj U) :
    (((eqToHom (congrArg orderedTensor (congrArg (A :: ·) h))).app U).toFun
      (PointedSmash.mk a x)) =
      PointedSmash.mk a (((eqToHom (congrArg orderedTensor h)).app U).toFun x) := by
  subst r
  rw [eqToHom_refl, eqToHom_refl]
  rfl

theorem nativeReadOrdered_packed (Y : PtSSet.{0}) (r : ι → ℕ) (U : SimplexCategoryᵒᵖ)
    (z : simplexParameter U.unop.len) (x : ∀ i, (maySingularPower Y (r i)).obj U) (b : Bool)
    (l : List ι) :
    let h := congrArg orderedTensor (maySingularPower_map_map Y r l)
    (nativeReadOrdered Y U z (l.map r)).toFun
      (((eqToHom h.symm).app U).toFun (packedTensor (fun i ↦ maySingularPower Y (r i)) U x b l)) =
    packedPowerValue Y r (fun i ↦ nativeSimplexRead Y U (r i) (x i) z) b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let A := maySingularPower Y (r i)
    let h := (maySingularPower_map_map Y r l).symm
    let t := packedTensor (fun i ↦ maySingularPower Y (r i)) U x b l
    change (nativeReadOrdered Y U z (r i :: l.map r)).toFun
      (((eqToHom (congrArg orderedTensor (congrArg (A :: ·) h))).app U).toFun
        (PointedSmash.mk (x i) t)) =
      nativePowerProduct Y (nativeSimplexRead Y U (r i) (x i) z) _
    rw [orderedTensor_cons_cast_mk A h U (x i) t]
    exact congrArg (nativePowerProduct Y (nativeSimplexRead Y U (r i) (x i) z)) ih

universe u

variable (X : PtSSet.{u}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem nativeSmallLabelAct_packed (r : ι → ℕ) (f : ∀ i, SM X (r i))
    (x : ∀ i, smallValue X (r i)) (b : Bool) (l : List ι) :
    nativeSmallLabelAct X (l.map r).sum
      (orderedLabel (P := selfEqDiscreteFixedSmash X) f l)
      (packedPowerValue (smallPointed X) r x b l) =
    packedPowerValue (smallPointed X) r (fun i ↦ nativeSmallLabelAct X (r i) (f i) (x i)) b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let P := selfEqDiscreteFixedSmash X
    let g : SM X (l.map r).sum := orderedLabel (P := P) f l
    let y := packedPowerValue (smallPointed X) r x b l
    exact (nativeSmallLabelAct_tensor X (r i) (l.map r).sum (f i) g (x i) y).trans
      (congrArg (nativePowerProduct (smallPointed X) (nativeSmallLabelAct X (r i) (f i) (x i))) ih)

end StableAdams.EvenPicardSpectrum.MayRectification
