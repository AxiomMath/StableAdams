module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.FreePair
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.VertexSet
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cube weights of normal forms in `𝔖K`

For a simplicial set `K`, the normal form `normB n σ F` of a flagged simplex is a list
of normal beads. A bead `b` of dimension `b.m + 1` is a point of the cube
`𝔖Δ[b.m + 1](0, b.m + 1) = (Δ[1])^{b.m}`, so its **cube dimension** is `b.m`.

* `wt l = Σ (b.m + 1)`, `pot l = Σ b.m`;
* **`normB_wt_le`**: `wt (normB n σ F) ≤ n` (restriction, splitting and Eilenberg–Zilber never
  raise the total dimension);
* **`normB_pot_le`**: `pot (normB n σ F) ≤ n - 1`;
* **`normB_pot_eq`**: for `n ≥ 2`, `pot (normB n σ F) = n - 1` forces `σ` nondegenerate and `F`
  flanked with full top set (the bead `(σ, F)` is normal), i.e. every boundary point of the cube
  loses at least one cube dimension;
* for a monomorphism `i : L ⟶ K`, `muL i l = Σ_{b ∉ L} b.m` (cube dimension outside `L`),
  `muL_normB_push`: it vanishes on normal forms of simplices of `L`;
* **`muL_face`**: `muL` of the normal form of a face/degeneracy of a simplex of `𝔖K(x, y)` is at
  most `muL` of the normal form of the simplex.

These are the measure inequalities of the cube filtration of `𝔖K(x, y)` relative to `𝔖L`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

variable {K : SSet.{u}} {q : ℕ}

/-- Total dimension of a bead list. -/
def wt (l : List (NB K q)) : ℕ := (l.map fun b => b.m + 1).sum

/-- Total cube dimension of a bead list. -/
def pot (l : List (NB K q)) : ℕ := (l.map NB.m).sum

@[simp] lemma wt_nil : wt ([] : List (NB K q)) = 0 := rfl
@[simp] lemma pot_nil : pot ([] : List (NB K q)) = 0 := rfl

lemma wt_append (l l' : List (NB K q)) : wt (l ++ l') = wt l + wt l' := by
  unfold wt; rw [List.map_append, List.sum_append]

lemma pot_append (l l' : List (NB K q)) : pot (l ++ l') = pot l + pot l' := by
  unfold pot; rw [List.map_append, List.sum_append]

lemma wt_eq (l : List (NB K q)) : wt l = pot l + l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change b.m + 1 + wt l = b.m + pot l + (l.length + 1)
    rw [ih]; omega

lemma pot_le_of_wt {l : List (NB K q)} {n : ℕ} (h : wt l ≤ n) : pot l ≤ n - 1 := by
  rw [wt_eq] at h
  rcases l with _ | ⟨b, l⟩
  · exact Nat.zero_le _
  · simp only [List.length_cons] at h; omega

lemma mkB_wt (m : ℕ) (τ : K _⦋m⦌) (F : Fl m q) : wt (mkB m τ F) = m := by
  rcases m with _ | m
  · rfl
  · change m + 1 + 0 = m + 1; rfl

lemma ezB_wt_le {n : ℕ} (σ : K _⦋n⦌) (F : Fl n q) : wt (ezB σ F) ≤ n := by
  obtain ⟨m, s, hs, τ, h⟩ := K.exists_nonDegenerate σ
  rw [ezB_eq σ F s τ h, mkB_wt]
  exact SimplexCategory.len_le_of_epi s

lemma top_card_lt {n : ℕ} (F : Fl n q) (hU : F.top ≠ Finset.univ) : F.top.card - 1 < n := by
  have h1 : F.top.card < (Finset.univ : Finset (Fin (n + 1))).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := F.top_ne.card_pos
  omega

/-- **Normal forms do not raise the total dimension.** -/
theorem normB_wt_le : ∀ (n : ℕ) (σ : K _⦋n⦌) (F : Fl n q), wt (normB n σ F) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ F
  by_cases hU : F.top = Finset.univ
  · by_cases hJ : F.intJ.Nonempty
    · have hj := F.jn_spec hJ
      rw [normB_J σ F hU hJ, wt_append]
      have h1 := ih _ (by omega) (K.map (ivl 0 (F.jn hJ).val n (by omega)).op σ)
        (F.lp _ (F.jn_spec hJ).1)
      have h2 := ih (n - (F.jn hJ).val) (by omega)
        (K.map (ivl (F.jn hJ).val (n - (F.jn hJ).val) n (by omega)).op σ)
        (F.rp _ _ (by omega) (F.jn_spec hJ).1)
      omega
    · rw [normB_ez σ F hU hJ]
      exact ezB_wt_le σ F
  · rw [normB_ne σ F hU]
    exact (ih _ (top_card_lt F hU) _ _).trans (top_card_lt F hU).le

/-- **Normal forms do not raise the cube dimension.** -/
theorem normB_pot_le (n : ℕ) (σ : K _⦋n⦌) (F : Fl n q) : pot (normB n σ F) ≤ n - 1 :=
  pot_le_of_wt (normB_wt_le n σ F)

lemma bot_eq_of_intJ {n : ℕ} (F : Fl n q) (hJ : ¬ F.intJ.Nonempty) :
    F.bot = {0, Fin.last n} := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    by_contra hne
    simp only [not_or] at hne
    refine hJ ⟨t, (F.mem_intJ t).2 ⟨ht, ?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos t.val with h | h
      · exact absurd (Fin.ext h) hne.1
      · exact h
    · have := t.isLt
      rcases Nat.lt_or_ge t.val n with h | h
      · exact h
      · exact absurd (Fin.ext (by simp; omega)) hne.2
  · rintro (rfl | rfl)
    · exact F.h0
    · exact F.hl

/-- **Boundary points lose cube dimension**: for `n ≥ 2`, if the normal form of `(σ, F)` has
cube dimension `n - 1`, then `σ` is nondegenerate and `F` is flanked with full top. -/
theorem normB_pot_eq {n : ℕ} (hn : 2 ≤ n) (σ : K _⦋n⦌) (F : Fl n q)
    (h : pot (normB n σ F) = n - 1) :
    σ ∈ K.nonDegenerate n ∧ F.bot = {0, Fin.last n} ∧ F.top = Finset.univ := by
  by_cases hU : F.top = Finset.univ
  · by_cases hJ : F.intJ.Nonempty
    · have hj := F.jn_spec hJ
      rw [normB_J σ F hU hJ, pot_append] at h
      have h1 := normB_pot_le _ (K.map (ivl 0 (F.jn hJ).val n (by omega)).op σ)
        (F.lp _ (F.jn_spec hJ).1)
      have h2 := normB_pot_le (n - (F.jn hJ).val)
        (K.map (ivl (F.jn hJ).val (n - (F.jn hJ).val) n (by omega)).op σ)
        (F.rp _ _ (by omega) (F.jn_spec hJ).1)
      omega
    · refine ⟨?_, bot_eq_of_intJ F hJ, hU⟩
      rw [normB_ez σ F hU hJ] at h
      obtain ⟨m, s, hs, τ, hσ⟩ := K.exists_nonDegenerate σ
      rw [ezB_eq σ F s τ hσ] at h
      have hm := SimplexCategory.len_le_of_epi s
      change m ≤ n at hm
      have hpw := wt_eq (mkB m τ.1 (F.push s (epi_zero s) (epi_last s)))
      rw [mkB_wt, h] at hpw
      have hlen : (mkB m τ.1 (F.push s (epi_zero s) (epi_last s))).length ≤ 1 ∧
          (m ≠ 0 → (mkB m τ.1 (F.push s (epi_zero s) (epi_last s))).length = 1) ∧
          (m = 0 → (mkB m τ.1 (F.push s (epi_zero s) (epi_last s))).length = 0) := by
        rcases m with _ | m <;> simp [mkB]
      have hmn : m = n := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · have := hlen.2.2 h0; omega
        · have := hlen.2.1 (by omega); omega
      subst hmn
      have := SimplexCategory.eq_id_of_epi s
      subst this
      rw [hσ]
      simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
      exact τ.2
  · exfalso
    rw [normB_ne σ F hU] at h
    have h1 := normB_pot_le _ (K.map F.eU.op σ) F.restr
    have h2 := top_card_lt F hU
    omega

/-! ### Cube dimension outside a subcomplex -/

section Mu

variable {L : SSet.{u}} (i : L ⟶ K)

open Classical in
/-- **The cube dimension outside `L`** of a bead list. -/
def muL (l : List (NB K q)) : ℕ := (l.map fun b => if InL i b then 0 else b.m).sum

@[simp] lemma muL_nil : muL i ([] : List (NB K q)) = 0 := rfl

lemma muL_append (l l' : List (NB K q)) : muL i (l ++ l') = muL i l + muL i l' := by
  unfold muL; rw [List.map_append, List.sum_append]

lemma muL_cons (b : NB K q) (l : List (NB K q)) :
    muL i (b :: l) = (open Classical in if InL i b then 0 else b.m) + muL i l := by
  unfold muL; rw [List.map_cons, List.sum_cons]

lemma muL_le_pot (l : List (NB K q)) : muL i l ≤ pot l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [muL_cons]
    change _ ≤ b.m + pot l
    split_ifs <;> omega

lemma muL_eq_zero_of {l : List (NB K q)} (h : ∀ b ∈ l, InL i b) : muL i l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [muL_cons, ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]
    simp [h b List.mem_cons_self]

lemma muL_flatMap {α : Type*} (l : List α) (f : α → List (NB K q)) :
    muL i (l.flatMap f) = (l.map fun a => muL i (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, muL_append, ih, List.map_cons, List.sum_cons]

variable [Mono i]

/-- **Normal forms of simplices of `L` lie in `L`.** -/
lemma normB_inL {n : ℕ} (σ' : L _⦋n⦌) (F : Fl n q) : ∀ b ∈ normB n (i.app _ σ') F, InL i b := by
  rw [normB_push_mono i n σ' F]
  intro b hb
  obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
  exact ⟨b'.τ, rfl⟩

lemma muL_normB_push {n : ℕ} (σ' : L _⦋n⦌) (F : Fl n q) : muL i (normB n (i.app _ σ') F) = 0 :=
  muL_eq_zero_of i (normB_inL i σ' F)

/-- `muL` of the normal form of a bead's face is at most its own contribution. -/
lemma muL_normB_bead {k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (b : NB K q) :
    muL i (normB (b.m + 1) b.τ (b.F.reidx φ)) ≤ (open Classical in if InL i b then 0 else b.m) := by
  split_ifs with hb
  · obtain ⟨τ', hτ'⟩ := hb
    rw [← hτ', muL_normB_push]
  · exact (muL_le_pot i _).trans ((normB_pot_le _ _ _).trans (by simp))

/-- The normal-form list of a hom simplex of `𝔖K`. -/
abbrev nfh {x y : K _⦋0⦌}
    (f : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj (op ⦋q⦌)) :
    List (NB K q) :=
  (nfF q).map (X := mkO K q x) (Y := mkO K q y) f

/-- **Faces and degeneracies do not raise `muL`.** -/
theorem muL_face {k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) {x y : K _⦋0⦌}
    (f : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj (op ⦋q⦌)) :
    muL i (nfh ((EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).map φ.op f))
      ≤ muL i (nfh f) := by
  obtain ⟨⟨l, hn, hc⟩, rfl⟩ := (nfEquiv q x y).surjective f
  have e1 : nfh (nfEquiv q x y ⟨l, hn, hc⟩) = l := nfF_rz l x y hc hn
  have e2 : nfh ((EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).map φ.op
      (nfEquiv q x y ⟨l, hn, hc⟩)) = l.flatMap fun b => normB (b.m + 1) b.τ (b.F.reidx φ) :=
    nf_face φ l x y hc
  rw [e1, e2, muL_flatMap]
  clear e1 e2 hn hc
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, muL_cons]
    exact Nat.add_le_add (muL_normB_bead i φ b) ih

end Mu

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
