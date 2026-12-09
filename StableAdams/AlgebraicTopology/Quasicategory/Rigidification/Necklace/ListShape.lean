module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Gluing
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.PosetNerveIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every necklace shape is a list shape; every necklace is a gadget

* `nshape_ext`: necklace shapes with the same length and the same joints are equal;
* **`exists_shL`**: every necklace shape `S` is `shL l` for a list `l` of bead dimensions (split
  off the first bead at the least positive joint);
* **`neck_gadget`**: for every necklace `T`, `𝔖T(α, ω)` is weakly contractible.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

/-- Necklace shapes with the same length and joints are equal. -/
lemma nshape_ext {S S' : NShape} (hN : S.N = S'.N)
    (hJ : ∀ (v : ℕ) (h : v < S.N + 1) (h' : v < S'.N + 1),
      (⟨v, h⟩ : Fin (S.N + 1)) ∈ S.J ↔ (⟨v, h'⟩ : Fin (S'.N + 1)) ∈ S'.J) : S = S' := by
  obtain ⟨N, J, h0, hN₀⟩ := S
  obtain ⟨N', J', h0', hN₀'⟩ := S'
  simp only at hN
  subst hN
  have : J = J' := by
    ext v
    exact hJ v.val v.isLt v.isLt
  subst this
  rfl

lemma mem_J_iff (l : List ℕ) (v : ℕ) (h : v < (shL l).N + 1) :
    (⟨v, h⟩ : Fin ((shL l).N + 1)) ∈ (shL l).J ↔ isJ l v = true :=
  mem_J_shL l ⟨v, h⟩

/-- **Every necklace shape is a list shape.** -/
theorem exists_shL : ∀ (n : ℕ) (S : NShape), S.N = n → ∃ l, S = shL l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn
  by_cases h0 : n = 0
  · subst h0
    refine ⟨[], nshape_ext hn fun v h h' => ?_⟩
    have hv : v = 0 := by rw [hn] at h; omega
    subst hv
    rw [mem_J_iff]
    exact iff_of_true (memv rfl S.h0) (isJ_zero [])
  · classical
    let T := S.J.filter fun v => 0 < v.val
    have hT : T.Nonempty := ⟨Fin.last S.N, Finset.mem_filter.2 ⟨S.hN, by simp; omega⟩⟩
    let j := T.min' hT
    have hjT : j ∈ T := Finset.min'_mem T hT
    have hjJ : j ∈ S.J := (Finset.mem_filter.1 hjT).1
    have hjpos : 0 < j.val := (Finset.mem_filter.1 hjT).2
    have hjle : j.val ≤ S.N := Nat.lt_succ_iff.1 j.isLt
    have hmin : ∀ v ∈ S.J, 0 < v.val → j.val ≤ v.val := fun v hv hv0 =>
      Finset.min'_le T v (Finset.mem_filter.2 ⟨hv, hv0⟩)
    let S' : NShape :=
      { N := S.N - j.val
        J := Finset.univ.filter fun v : Fin (S.N - j.val + 1) =>
          (⟨v.val + j.val, by omega⟩ : Fin (S.N + 1)) ∈ S.J
        h0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, memv (by simp) hjJ⟩
        hN := Finset.mem_filter.2 ⟨Finset.mem_univ _, memv (by simp; omega) S.hN⟩ }
    obtain ⟨l', hl'⟩ := ih (S.N - j.val) (by omega) S' rfl
    have key : ∀ (R : NShape) (_ : R = shL l') (w : ℕ) (hw : w < R.N + 1),
        (⟨w, hw⟩ : Fin (R.N + 1)) ∈ R.J ↔ isJ l' w = true := by
      intro R hR
      subst hR
      exact mem_J_iff l'
    have htot : tot l' = S.N - j.val := by
      have := congrArg NShape.N hl'
      exact this.symm
    refine ⟨(j.val - 1) :: l', nshape_ext ?_ fun v h h' => ?_⟩
    · change S.N = j.val - 1 + 1 + tot l'
      omega
    · rw [mem_J_iff, isJ_cons]
      constructor
      · intro hv
        by_cases hv0 : v = 0
        · exact Or.inl hv0
        · have hjv : j.val ≤ v := hmin _ hv (by simp; omega)
          refine Or.inr ⟨by omega, ?_⟩
          rw [← key S' hl' (v - (j.val - 1 + 1)) (by change _ < S.N - j.val + 1; omega)]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, memv
            (show v - (j.val - 1 + 1) + j.val = v by omega) hv⟩
      · rintro (hv0 | ⟨hjv, hv⟩)
        · subst hv0; exact memv rfl S.h0
        · rw [← key S' hl' (v - (j.val - 1 + 1)) (by change _ < S.N - j.val + 1; omega)] at hv
          exact memv (show v = v - (j.val - 1 + 1) + j.val by omega) (Finset.mem_filter.1 hv).2

/-- **Every necklace is a gadget**: `𝔖T(α, ω)` is weakly contractible. -/
theorem neck_gadget (S : NShape) : WContr (EnrichedCategory.Hom (V := SSet.{u})
    (Rig.mk (nα S) : Rig (neck.{u} S)) (Rig.mk (nω S))) := by
  obtain ⟨l, rfl⟩ := exists_shL S.N S rfl
  exact neck_gadget_list l

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
