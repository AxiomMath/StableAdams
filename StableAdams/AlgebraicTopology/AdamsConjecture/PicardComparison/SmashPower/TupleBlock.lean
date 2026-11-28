module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointMonoid
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι κ : Type}

theorem packedPowerValue_base (Y : PtSSet.{0}) (r : ι → ℕ)
    (x : ∀ i, nativePowerValue Y (r i)) (b : Bool) (l : List ι)
    (h : ∃ i ∈ l, x i = nativePowerBase Y (r i)) :
    packedPowerValue Y r x b l = nativePowerBase Y (l.map r).sum := by
  induction l with
  | nil => obtain ⟨i, hi, _⟩ := h; exact (List.not_mem_nil hi).elim
  | cons i l ih =>
    obtain ⟨j, hj, hb⟩ := h
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (congrArg (fun z ↦ nativePowerProduct Y z (packedPowerValue Y r x b l)) hb).trans
        (nativePowerProduct_base_left Y _ _ _)
    · exact (congrArg (nativePowerProduct Y (x i) ·) (ih ⟨j, hj, hb⟩)).trans
        (nativePowerProduct_base_right Y _ _ _)

theorem packedPowerValue_true_prod (Y : PtSSet.{0}) (r : ι → ℕ)
    (x : ∀ i, nativePowerValue Y (r i)) (l : List ι) :
    letI := nativeTotalValueMonoid Y
    (⟨(l.map r).sum, packedPowerValue Y r x true l⟩ : nativeTotalValue Y) =
      (l.map (fun i ↦ (⟨r i, x i⟩ : nativeTotalValue Y))).prod := by
  letI := nativeTotalValueMonoid Y
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg (nativeTotalProduct Y ⟨r i, x i⟩ ·) ih

theorem packedPowerValue_append (Y : PtSSet.{0}) (r : ι → ℕ)
    (x : ∀ i, nativePowerValue Y (r i)) (l k : List ι) :
    (⟨((l ++ k).map r).sum, packedPowerValue Y r x true (l ++ k)⟩ : nativeTotalValue Y) =
      nativeTotalProduct Y ⟨(l.map r).sum, packedPowerValue Y r x true l⟩
        ⟨(k.map r).sum, packedPowerValue Y r x true k⟩ := by
  letI := nativeTotalValueMonoid Y
  rw [packedPowerValue_true_prod, packedPowerValue_true_prod, packedPowerValue_true_prod, List.map_append]
  exact nativeTotalFold_append Y _ _

theorem packedPowerValue_flat (Y : PtSSet.{0}) (r : ι → ℕ) (B : κ → List ι)
    (x : ∀ i, nativePowerValue Y (r i)) (l : List κ) :
    let s := fun j ↦ ((B j).map r).sum
    let z := fun j ↦ packedPowerValue Y r x true (B j)
    (⟨((l.flatMap B).map r).sum, packedPowerValue Y r x true (l.flatMap B)⟩ : nativeTotalValue Y) =
      ⟨(l.map s).sum, packedPowerValue Y s z true l⟩ := by
  intro s z
  induction l with
  | nil => rfl
  | cons j l ih =>
    exact (packedPowerValue_append Y r x (B j) (l.flatMap B)).trans
      (congrArg (nativeTotalProduct Y ⟨s j, z j⟩ ·) ih)

end StableAdams.EvenPicardSpectrum.MayRectification
