module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.OrderedFiber
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LabelledFamily
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SequentialMappingCone.OperadicTensor StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem mayFiberList_eq_fibL {m n : ℕ} (d : pointed m ⟶ pointed n) (j : Fin n) :
    fiberList d j = fibL (fun i ↦ d.1 i.succ) j.succ := by
  have hf : (fibL (fun i ↦ d.1 i.succ) j.succ).Pairwise (· ≤ ·) :=
    ((List.sortedLT_finRange m).pairwise.imp (fun h ↦ le_of_lt h)).filter _
  have hs : (fiberList d j).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hn : (fiberList d j).Nodup := Finset.sort_nodup _ _
  apply List.Perm.eq_of_pairwise' hs hf
  apply List.perm_of_nodup_nodup_toFinset_eq hn (nodup_fibL _ _)
  ext i
  rw [List.mem_toFinset, List.mem_toFinset]
  exact (mem_fiberList d j i).trans (mem_fibL (fun k : Fin m ↦ d.1 k.succ) j.succ i).symm

end StableAdams.EvenPicardSpectrum.MayRectification
