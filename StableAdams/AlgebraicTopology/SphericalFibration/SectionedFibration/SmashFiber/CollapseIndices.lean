module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.CollapseIndex
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.UnionMap
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.CoordinateSubspace
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (U : Rig n) (J : Finset (Fin (n + 1)))

def positiveIndices : Finset (Finset (Fin (n + 1))) :=
  U.carrier.powerset.filter (fun c => (0 : Fin (n + 1)) ∈ c ∧ ∃ j ∈ J, j ∉ c)

theorem mem_positiveIndices {c : Finset (Fin (n + 1))} :
    c ∈ positiveIndices U J ↔
      c ⊆ U.carrier ∧ (0 : Fin (n + 1)) ∈ c ∧ ∃ j ∈ J, j ∉ c := by
  simp only [positiveIndices, Finset.mem_filter, Finset.mem_powerset]

variable (Yf : CWFactors.{u} n)
  (hJ : J ⊆ U.carrier) (h0 : (0 : Fin (n + 1)) ∉ J)

include hJ h0 in
theorem positive_union_carrier :
    (positiveIndices U J).sup (piece (Ffun Yf) U) =
      {x | ∃ j : Crd U, j.val.succ ∈ J ∧ coord Yf x j = Yf.y₀ j.val} := by
  ext x
  constructor
  · intro hx
    simp only [Finset.sup_eq_iSup, Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
    obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨hcU, hc0, j, hj, hjc⟩ := (mem_positiveIndices U J).1 hc
    have hj0 : j ≠ 0 := by intro h; subst j; exact h0 hj
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.succ = j := ⟨j.pred hj0, Fin.succ_pred j hj0⟩
    rw [piece_of (Ffun Yf) U c hc0 hcU] at hx
    change x ∈ range (Fmap Yf (incl hcU)) at hx
    rw [range_Fmap_incl] at hx
    exact ⟨⟨i, hJ hj⟩, hj, hx ⟨i, hJ hj⟩ hjc⟩
  · rintro ⟨j, hj, hx⟩
    let c := U.carrier.erase j.val.succ
    have hc0 : (0 : Fin (n + 1)) ∈ c :=
      Finset.mem_erase.2 ⟨(Fin.succ_ne_zero j.val).symm, U.base_mem⟩
    have hcU : c ⊆ U.carrier := Finset.erase_subset _ _
    have hc : c ∈ positiveIndices U J :=
      (mem_positiveIndices U J).2 ⟨hcU, hc0, j.val.succ, hj, Finset.notMem_erase _ _⟩
    apply (show piece (Ffun Yf) U c ⊆ (positiveIndices U J).sup (piece (Ffun Yf) U) from
      Finset.le_sup hc)
    rw [piece_of (Ffun Yf) U c hc0 hcU]
    change x ∈ range (Fmap Yf (incl hcU))
    rw [range_Fmap_incl]
    intro k hk
    have hkj : k = j := by
      apply Subtype.ext
      apply Fin.succ_injective
      by_contra hn
      exact hk (Finset.mem_erase.2 ⟨hn, k.property⟩)
    subst k
    exact hx

variable {m : ℕ} (d : Fin (n + 1) → Fin (m + 1))
  (I : Fin (n + 1) → ℕ) (s : Fin (m + 1))

def blockSubset : Rig n :=
  ⟨pointedFibre d 0 s, mem_pointedFibre.2 (Or.inl rfl)⟩

def blockPositive : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun j => d j = s ∧ 0 < I j)

def blockCollapse : Finset (Finset (Fin (n + 1))) := by
  classical
  exact insert {0} (Finset.univ.filter (fun c => c ∈ collapseIndex d 0 0 I s))

theorem blockCollapse_valid {c : Finset (Fin (n + 1))} (hc : c ∈ blockCollapse d I s) :
    (0 : Fin (n + 1)) ∈ c ∧ c ⊆ (blockSubset d s).carrier := by
  classical
  rcases Finset.mem_insert.1 hc with rfl | hc
  · exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.2 (blockSubset d s).base_mem⟩
  · have h := (Finset.mem_filter.1 hc).2
    exact ⟨h.1, h.2.1.1⟩

variable (hd : d 0 = 0) (hs : s ≠ 0)

include hd hs in
theorem blockPositive_nonzero : (0 : Fin (n + 1)) ∉ blockPositive d I s := by
  intro h
  exact hs (((Finset.mem_filter.1 h).2.1).symm.trans hd)

theorem blockPositive_subset : blockPositive d I s ⊆ (blockSubset d s).carrier := by
  intro j hj
  exact mem_pointedFibre.2 (Or.inr (Finset.mem_filter.1 hj).2.1)

include hd hs in
theorem blockCollapse_positive
    (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a => d a = s), I a) :
    blockCollapse d I s = positiveIndices (blockSubset d s) (blockPositive d I s) := by
  classical
  have hne : (blockPositive d I s).Nonempty := by
    obtain ⟨a, ha, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2,
      Nat.pos_of_ne_zero hi⟩⟩
  ext c
  constructor
  · intro hc
    have hv := blockCollapse_valid d I s hc
    refine (mem_positiveIndices _ _).2 ⟨hv.2, hv.1, ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · obtain ⟨j, hj⟩ := hne
      exact ⟨j, hj, fun hj0 => blockPositive_nonzero d I s hd hs
        ((Finset.mem_singleton.1 hj0) ▸ hj)⟩
    · have hh := (Finset.mem_filter.1 hc).2
      obtain ⟨j, hj, hIj⟩ := (rigidImage_eq_base_iff_of_pos hd hs hh.1 hh.2.1.1 hp).1 hh.2.2
      have hjc := (Finset.mem_sdiff.1 hj).2
      have hjs : d j = s := by
        rcases mem_pointedFibre.1 (Finset.mem_sdiff.1 hj).1 with rfl | h
        · exact False.elim (hjc hh.1)
        · exact h
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjs, hIj⟩, hjc⟩
  · intro hc
    obtain ⟨hcU, hc0, j, hj, hjc⟩ := (mem_positiveIndices _ _).1 hc
    apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, hc0, ⟨hcU, ?_⟩, ?_⟩
    · intro h
      exact hjc (h (blockPositive_subset d I s hj))
    · apply (rigidImage_eq_base_iff_of_pos hd hs hc0 hcU hp).2
      exact ⟨j, Finset.mem_sdiff.2 ⟨blockPositive_subset d I s hj, hjc⟩,
        (Finset.mem_filter.1 hj).2.2⟩

end StableAdams.SectionedSmashFibration
