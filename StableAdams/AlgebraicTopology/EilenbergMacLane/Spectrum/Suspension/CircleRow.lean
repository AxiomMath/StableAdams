module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelModule
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.CircleShift
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.Shift
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The circle rows and their normalized Moore complexes

* `circle_face_val`: the face `d_i : S¹_{m+2} → S¹_{m+1}` sends `j` to `j` for `j ≤ i` (to `0` if `j = m + 2`) and to
  `j - 1` for `j > i`;
* `push_smashLeft_apply`: pushforward along `g ∧ 1_F` on coordinates `j ∧ f`;
* `cirRow M F : p ↦ Vec M (S¹_p ∧ F)`, a simplicial `ℤ`-module, and **`isZero_moore_cirRow`**: its normalized Moore
  complex vanishes in every degree `≥ 2` (the last two faces are jointly injective there).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Finset

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.GammaConnectivity

theorem succAbove_lt_iff_val {m : ℕ} (i : Fin (m + 2)) (t : Fin (m + 1)) (j : Fin (m + 2)) :
    Fin.succAbove i t < j ↔ (if (t : ℕ) < i then (t : ℕ) else (t : ℕ) + 1) < j := by
  rcases lt_or_ge t.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left (by simpa [Fin.lt_def] using h)]
    simp [Fin.lt_def]
  · rw [Fin.succAbove_of_le_castSucc _ _ h, ite_eq_right (by simp [Fin.le_def] at h; omega)]
    simp [Fin.lt_def]

theorem cnt_succAbove {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 2)) :
    Circle.cnt (Fin.succAbove i) j = if (j : ℕ) ≤ i then (j : ℕ) else (j : ℕ) - 1 := by
  unfold Circle.cnt
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h
  · have : (univ.filter fun t : Fin (m + 1) => Fin.succAbove i t < j) =
        univ.filter fun t : Fin (m + 1) => (t : ℕ) < (j : ℕ) := by
      ext t; simp only [mem_filter, mem_univ, true_and, succAbove_lt_iff_val]
      split_ifs <;> omega
    rw [this, Fin.card_filter_val_lt]
    omega
  · have : (univ.filter fun t : Fin (m + 1) => Fin.succAbove i t < j) =
        univ.filter fun t : Fin (m + 1) => (t : ℕ) < (j : ℕ) - 1 := by
      ext t; simp only [mem_filter, mem_univ, true_and, succAbove_lt_iff_val]
      split_ifs <;> omega
    rw [this, Fin.card_filter_val_lt]
    omega

/-- **The face action on the circle.** -/
theorem circle_face_val {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 2)) :
    ((circle.map (SimplexCategory.δ i).op).toFun j : ℕ) =
      if (j : ℕ) ≤ i then (if (j : ℕ) < m + 1 then (j : ℕ) else 0) else (j : ℕ) - 1 := by
  change (Circle.act (SimplexCategory.δ i).toOrderHom j : ℕ) = _
  unfold Circle.act
  have hc : Circle.cnt (SimplexCategory.δ i).toOrderHom j = if (j : ℕ) ≤ i then (j : ℕ) else (j : ℕ) - 1 :=
    cnt_succAbove i j
  rw [hc]
  have hj := j.isLt
  split_ifs <;> simp_all <;> omega

section SmashLeft

variable {M : Type} [AddCommGroup M] {C C' F : FinPt}

theorem smashPair_succ_injective_left {m n : ℕ} (f : Fin n) :
    Function.Injective (fun j : Fin (m + 1) => smashPair j f.succ) := by
  intro j j' h
  simp only at h
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨b', rfl⟩
  · rfl
  · rw [smashPair_zero_left, eq_comm, smashPair_eq_zero_iff] at h
    simp [Fin.succ_ne_zero] at h
  · rw [smashPair_zero_left, smashPair_eq_zero_iff] at h
    simp [Fin.succ_ne_zero] at h
  · rw [(smashPair_inj h).1]

theorem filter_smashMap_left (g : C ⟶ C') (f : Fin F.n) {j : C'.Elt} (hj : j ≠ 0) :
    univ.filter (fun k => (smashHom g (𝟙 F)).toFun k = smashPair j f.succ) =
      (univ.filter (fun j' => g.toFun j' = j)).map
        ⟨fun j' => smashPair j' f.succ, smashPair_succ_injective_left f⟩ := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
  obtain ⟨a, b, rfl⟩ := exists_smashPair (m := C.n) (n := F.n) k
  rw [smashHom_toFun, smashMap_smashPair _ _ g.map_zero (FinPt.Hom.map_zero (𝟙 F))]
  change smashPair (g.toFun a) b = smashPair j f.succ ↔ _
  have hne : smashPair j f.succ ≠ 0 := by
    rw [Ne, smashPair_eq_zero_iff]; simp [Fin.succ_ne_zero, hj]
  constructor
  · intro h
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · exact absurd (h.symm.trans (smashPair_zero_right _)) hne
    rcases Fin.eq_zero_or_eq_succ (g.toFun a) with h0 | ⟨c, hc⟩
    · rw [h0, smashPair_zero_left] at h; exact absurd h.symm hne
    rcases Fin.eq_zero_or_eq_succ j with h0 | ⟨j0, rfl⟩
    · exact absurd h0 hj
    rw [hc] at h
    obtain ⟨h1, h2⟩ := smashPair_inj h
    refine ⟨a, by rw [hc, h1], ?_⟩
    rw [h2]
  · rintro ⟨a', ha', hk⟩
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a0, rfl⟩
    · exfalso
      have : smashPair a' f.succ ≠ 0 := by
        rw [Ne, smashPair_eq_zero_iff]
        simp only [Fin.succ_ne_zero, or_false]
        rintro rfl
        rw [g.map_zero] at ha'
        exact hj ha'.symm
      rw [hk, smashPair_zero_left] at this
      exact this rfl
    rcases Fin.eq_zero_or_eq_succ a' with rfl | ⟨a1, rfl⟩
    · rw [g.map_zero] at ha'; exact absurd ha'.symm hj
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rw [smashPair_zero_right, smashPair_eq_zero_iff] at hk
      simp [Fin.succ_ne_zero] at hk
    obtain ⟨h1, h2⟩ := smashPair_inj hk
    subst h1; subst h2
    rw [ha']

/-- **Pushforward along `g ∧ 1_F` on coordinates.** -/
theorem push_smashLeft_apply (g : C ⟶ C') (v : Vec M (smashObj C F)) (f : Fin F.n) {j : C'.Elt} (hj : j ≠ 0) :
    (push (smashHom g (𝟙 F)) v).1 (smashPair j f.succ) =
      ∑ j' ∈ univ.filter (fun j' => g.toFun j' = j), v.1 (smashPair j' f.succ) := by
  have hne : smashPair j f.succ ≠ 0 := by
    rw [Ne, smashPair_eq_zero_iff]; simp [Fin.succ_ne_zero, hj]
  rw [push_apply_ne _ _ hne, filter_smashMap_left g f hj, Finset.sum_map]
  rfl

theorem vec_smash_ext {v w : Vec M (smashObj C F)}
    (h : ∀ (j : Fin C.n) (f : Fin F.n), v.1 (smashPair j.succ f.succ) = w.1 (smashPair j.succ f.succ)) : v = w := by
  refine Subtype.ext (funext fun k => ?_)
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
  · rw [v.2, w.2]
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k'
    have := h a b
    rwa [smashPair_succ_succ] at this

end SmashLeft

/-- `C ↦ C ∧ F`. -/
@[simps]
def smashRightFun (F : FinPt) : FinPt ⥤ FinPt where
  obj C := smashObj C F
  map g := smashHom g (𝟙 F)
  map_id C := smashHom_id' C F
  map_comp f g := by rw [← smashHom_comp', Category.comp_id]

variable (M : Type) [AddCommGroup M]

/-- **The circle row** `p ↦ Vec M (S¹_p ∧ F)`. -/
abbrev cirRow (F : FinPt) : SimplicialObject (ModuleCat.{0} ℤ) := circle ⋙ smashRightFun F ⋙ vecModule M

/-- The face formula with the circle's element types. -/
theorem circle_face_elt (m : ℕ) (i : Fin (m + 3)) (k : (circle.obj (op ⦋m + 2⦌)).Elt) :
    (((circle.map (SimplexCategory.δ i).op).toFun k : (circle.obj (op ⦋m + 1⦌)).Elt) : ℕ) =
      if (k : ℕ) ≤ i then (if (k : ℕ) < m + 2 then (k : ℕ) else 0) else (k : ℕ) - 1 :=
  circle_face_val (m := m + 1) i k

theorem circle_elt_lt (m : ℕ) (k : (circle.obj (op ⦋m⦌)).Elt) : (k : ℕ) < m + 1 := k.isLt

/-- **In degrees `≥ 2` the last two faces are jointly injective.** -/
theorem cirRow_faces_injective (F : FinPt) (m : ℕ) (y : (cirRow M F).obj (op ⦋m + 2⦌))
    (h₁ : ((cirRow M F).δ (Fin.last (m + 2))).hom y = 0)
    (h₂ : ((cirRow M F).δ (⟨m + 1, by omega⟩ : Fin (m + 3))).hom y = 0) : y = 0 := by
  have hl : ∀ (j : (circle.obj (op ⦋m + 2⦌)).Elt) (f : Fin F.n), j ≠ 0 → (j : ℕ) ≤ m + 1 →
      (y : Vec M (smashObj (circle.obj (op ⦋m + 2⦌)) F)).1 (smashPair j f.succ) = 0 := by
    intro j f hj0 hj
    have hj0' : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
    let j' : (circle.obj (op ⦋m + 1⦌)).Elt := (⟨j, by omega⟩ : Fin (m + 2))
    have hj'v : (j' : ℕ) = j := rfl
    have hj' : j' ≠ 0 := fun h => hj0' (by rw [← hj'v, h]; rfl)
    have e := congrArg (fun v : Vec M (smashObj (circle.obj (op ⦋m + 1⦌)) F) => v.1 (smashPair j' f.succ)) h₁
    replace e := (push_smashLeft_apply (M := M) (F := F)
      (circle.map (SimplexCategory.δ (Fin.last (m + 2))).op) y f hj').symm.trans e
    have hfil : univ.filter (fun k : (circle.obj (op ⦋m + 2⦌)).Elt =>
        (circle.map (SimplexCategory.δ (Fin.last (m + 2))).op).toFun k = j') = {j} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      have hk := circle_elt_lt _ k
      constructor
      · intro hk'
        have hv := congrArg Fin.val hk'
        rw [circle_face_elt, hj'v] at hv
        simp only [Fin.val_last] at hv
        refine Fin.ext ?_
        split_ifs at hv <;> omega
      · rintro rfl
        refine Fin.ext ?_
        rw [circle_face_elt, hj'v]
        simp only [Fin.val_last]
        split_ifs <;> omega
    rw [hfil, Finset.sum_singleton] at e
    exact e
  refine vec_smash_ext fun j f => ?_
  change _ = (0 : M)
  have hjs := circle_elt_lt _ (j.succ : (circle.obj (op ⦋m + 2⦌)).Elt)
  rcases Nat.lt_or_ge ((j.succ : (circle.obj (op ⦋m + 2⦌)).Elt) : ℕ) (m + 2) with hj | hj
  · exact hl j.succ f (Fin.succ_ne_zero _) (by omega)
  · let j' : (circle.obj (op ⦋m + 1⦌)).Elt := (⟨m + 1, by omega⟩ : Fin (m + 2))
    have hj'v : (j' : ℕ) = m + 1 := rfl
    have hj' : j' ≠ 0 := fun h => by have := congrArg Fin.val h; rw [hj'v] at this; exact absurd this (by simp)
    have e := congrArg (fun v : Vec M (smashObj (circle.obj (op ⦋m + 1⦌)) F) => v.1 (smashPair j' f.succ)) h₂
    replace e := (push_smashLeft_apply (M := M) (F := F)
      (circle.map (SimplexCategory.δ (⟨m + 1, by omega⟩ : Fin (m + 3))).op) y f hj').symm.trans e
    let a : (circle.obj (op ⦋m + 2⦌)).Elt := (⟨m + 1, by omega⟩ : Fin (m + 3))
    have hav : (a : ℕ) = m + 1 := rfl
    have hfil : univ.filter (fun k : (circle.obj (op ⦋m + 2⦌)).Elt =>
        (circle.map (SimplexCategory.δ (⟨m + 1, by omega⟩ : Fin (m + 3))).op).toFun k = j') = {a, j.succ} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      have hk := circle_elt_lt _ k
      constructor
      · intro hk'
        have hv := congrArg Fin.val hk'
        rw [circle_face_elt, hj'v] at hv
        split_ifs at hv
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext (by omega)
      · rintro (rfl | rfl)
        · refine Fin.ext ?_; rw [circle_face_elt, hj'v]; split_ifs <;> omega
        · refine Fin.ext ?_; rw [circle_face_elt, hj'v]; split_ifs <;> omega
    have hne : a ≠ j.succ := fun h => by have := congrArg Fin.val h; omega
    have ha0 : a ≠ 0 := fun h => by have := congrArg Fin.val h; rw [hav] at this; exact absurd this (by simp)
    rw [hfil, Finset.sum_pair hne, hl a f ha0 (by omega), zero_add] at e
    exact e

/-- **The normalized Moore complex of a circle row vanishes in degrees `≥ 2`.** -/
theorem isZero_moore_cirRow (F : FinPt) (m : ℕ) : IsZero ((moore (cirRow M F)).X (m + 2)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun z z' => (mooreIncl_injective _ _) ?_⟩
  have key : ∀ z : (moore (cirRow M F)).X (m + 2), mooreIncl _ _ z = 0 := fun z =>
    cirRow_faces_injective M F m _ (mooreIncl_face _ (m + 1) z (Fin.last (m + 1)))
      (mooreIncl_face _ (m + 1) z ⟨m, by omega⟩)
  rw [key z, key z']

end StableAdams.ConnectiveComplexKTheory.HZ
