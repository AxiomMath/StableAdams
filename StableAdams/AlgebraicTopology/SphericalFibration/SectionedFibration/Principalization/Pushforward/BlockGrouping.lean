module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SourceSupport
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashTensor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
noncomputable section
universe u

namespace StableAdams.BlockQuotientDescent

theorem isQuotientMap_finiteKPi {ι : Type} [Fintype ι]
    {A B : ι → Type u} [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, UCompactlyGeneratedSpace.{u} (A i)]
    [∀ i, UCompactlyGeneratedSpace.{u} (B i)]
    {q : ∀ i, A i → B i} (hq : ∀ i, IsQuotientMap (q i)) :
    IsQuotientMap (fun x : StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, A i) ↦
      (show StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, B i) from fun i ↦ q i (x i))) := by
  let e := (Fintype.equivFin ι).symm
  have : ∀ i, IsGeneratedBy
      StableAdams.ArithmeticFractureSquare.CompactTest.tests.{u} (A (e i)) := by
    intro i
    exact StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _
  have : ∀ i, IsGeneratedBy
      StableAdams.ArithmeticFractureSquare.CompactTest.tests.{u} (B (e i)) := by
    intro i
    exact StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _
  have hf := StableAdams.ArithmeticFractureSquare.CompactTest.isQuotientMap_kifyMap_piMap.{u}
    (A := fun i ↦ A (e i)) (B := fun i ↦ B (e i))
    (q := fun i ↦ ⟨q (e i), (hq (e i)).continuous⟩) (fun i ↦ hq (e i))
  have hk := (kSpaceKifyHomeo (∀ i, B (e i))).symm.isQuotientMap.comp
    (hf.comp (kSpaceKifyHomeo (∀ i, A (e i))).isQuotientMap)
  let ea := StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash.kHomeo (Homeomorph.piCongrLeft (Y := A) e)
  let eb := StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash.kHomeo (Homeomorph.piCongrLeft (Y := B) e)
  have h := eb.isQuotientMap.comp (hk.comp ea.symm.isQuotientMap)
  convert h using 1
  funext x
  apply eb.symm.injective
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  rfl

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (S : RS n)

def blockSourceIndex (s : Crd S) (j : Crd (blockSubset d.toFun s.val.succ)) :
    Crd (sourceSupport d S) :=
  ⟨j.val, (sourceSupport_mem d S j.val.succ).mpr (Or.inr (by
    have hj : d.toFun j.val.succ = s.val.succ := by
      rcases mem_pointedFibre.mp j.property with h | h
      · exact (Fin.succ_ne_zero _ h).elim
      · exact h
    rw [hj]
    exact ⟨s.property, Fin.succ_ne_zero _⟩))⟩

theorem source_image_nonzero (j : Crd (sourceSupport d S)) : d.toFun j.val.succ ≠ 0 := by
  rcases (sourceSupport_mem d S j.val.succ).mp j.property with h | h
  · exact (Fin.succ_ne_zero _ h).elim
  · exact h.2

def sourceBlockIndex (j : Crd (sourceSupport d S)) : Crd S :=
  ⟨(d.toFun j.val.succ).pred (source_image_nonzero d S j), by
    rw [Fin.succ_pred]
    rcases (sourceSupport_mem d S j.val.succ).mp j.property with h | h
    · exact (Fin.succ_ne_zero _ h).elim
    · exact h.1⟩

def sourceBlockInput (j : Crd (sourceSupport d S)) :
    Crd (blockSubset d.toFun (sourceBlockIndex d S j).val.succ) :=
  ⟨j.val, mem_pointedFibre.mpr (Or.inr (by
    simp only [sourceBlockIndex, Fin.succ_pred]))⟩

theorem sourceBlockIndex_blockSourceIndex (s : Crd S)
    (j : Crd (blockSubset d.toFun s.val.succ)) :
    sourceBlockIndex d S (blockSourceIndex d S s j) = s := by
  apply Subtype.ext
  apply Fin.succ_injective
  simp only [sourceBlockIndex, blockSourceIndex, Fin.succ_pred]
  rcases mem_pointedFibre.mp j.property with h | h
  · exact (Fin.succ_ne_zero _ h).elim
  · exact h

def blockGrouping (Y : CWFactors.{u} m) :
    Fobj Y (sourceSupport d S) ≃ₜ
      StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ s : Crd S, Fobj Y (blockSubset d.toFun s.val.succ)) where
  toFun x s j := coord Y x (blockSourceIndex d S s j)
  invFun y j := coord Y (y (sourceBlockIndex d S j)) (sourceBlockInput d S j)
  left_inv x := by
    funext j
    rfl
  right_inv y := by
    have evcongr {s t : Crd S} (h : s = t)
        (a : Crd (blockSubset d.toFun s.val.succ))
        (b : Crd (blockSubset d.toFun t.val.succ)) (hab : a.val = b.val) :
        HEq (coord Y (y s) a) (coord Y (y t) b) := by
      subst t
      have he : a = b := Subtype.ext hab
      subst b
      rfl
    funext s j
    exact eq_of_heq (evcongr (sourceBlockIndex_blockSourceIndex d S s j)
      (sourceBlockInput d S (blockSourceIndex d S s j)) j rfl)
  continuous_toFun := by
    exact continuous_toKSpace
      (Z := Fobj Y (sourceSupport d S))
      (Y := ∀ s : Crd S, Fobj Y (blockSubset d.toFun s.val.succ))
      (fun x s ↦ (show Fobj Y (blockSubset d.toFun s.val.succ) from
        fun j ↦ coord Y x (blockSourceIndex d S s j)))
      (continuous_pi
        (X := Fobj Y (sourceSupport d S))
        (A := fun s : Crd S ↦ Fobj Y (blockSubset d.toFun s.val.succ))
        (T := fun s : Crd S ↦ inferInstanceAs
          (TopologicalSpace (Fobj Y (blockSubset d.toFun s.val.succ))))
        (f := fun x s ↦ (show Fobj Y (blockSubset d.toFun s.val.succ) from
          fun j ↦ coord Y x (blockSourceIndex d S s j)))
        (fun s ↦ continuous_toF Y (S := blockSubset d.toFun s.val.succ)
          (fun x j ↦ coord Y x (blockSourceIndex d S s j))
          (fun j ↦ continuous_coord Y (blockSourceIndex d S s j))))
  continuous_invFun := continuous_toF Y _ fun j ↦
    (continuous_coord Y (sourceBlockInput d S j)).comp
      ((continuous_apply (sourceBlockIndex d S j)).comp (continuous_ofKSpace _))

end StableAdams.BlockQuotientDescent
