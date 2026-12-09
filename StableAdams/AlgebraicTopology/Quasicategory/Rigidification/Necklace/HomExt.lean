module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.OfWord
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps out of list necklaces are determined by their beads

* `AgreeB l f f'`: two maps `neck (shL l) ⟶ X` agree on the base point and on every bead;
* **`neck_ext`**: then they are equal;
* `glue_unique`: a map out of a list necklace is the glued map of its beads, as soon as it agrees
  with them bead by bead;
* `eq_map_headB`, `eq_tailIn`: a simplex of the list necklace `neck (shL (m :: l))` is a face of
  the head bead simplex or lies in the tail.
-/

open CategoryTheory Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open Simplicial

variable {X : SSet.{u}}

/-- Two maps out of a list necklace agree on all beads (and on the base point). -/
def AgreeB (l : List ℕ) (f f' : neck.{u} (shL l) ⟶ X) : Prop := match l, f, f' with
  | [], f, f' => f.app _ (nα (shL [])) = f'.app _ (nα (shL []))
  | m :: l, f, f' => f.app _ (headB m l) = f'.app _ (headB m l) ∧
      AgreeB l (tailIn m l ≫ f) (tailIn m l ≫ f')

/-- A simplex in the head bead is a face of the head bead simplex. -/
lemma eq_map_headB {m : ℕ} {l : List ℕ} {U : SimplexCategoryᵒᵖ} (a : (neck.{u} (shL (m :: l))).obj U)
    (ha : gF a.g < m + 1) :
    a = (neck.{u} (shL (m :: l))).map (cut (m := m) (l := l) a.g (nok_head a.ok ha)).op
      (headB m l) :=
  NSx.ext (by ext t : 3; rfl)

/-- A simplex beyond the head bead lies in the tail. -/
lemma eq_tailIn {m : ℕ} {l : List ℕ} {U : SimplexCategoryᵒᵖ} (a : (neck.{u} (shL (m :: l))).obj U)
    (ha : m + 1 ≤ gF a.g) :
    a = (tailIn.{u} m l).app U ⟨shift (m := m) (l := l) a.g ha, nok_shift a.ok ha⟩ := by
  refine NSx.ext ?_
  ext t : 3
  apply Fin.ext
  change (a.g.toOrderHom t).val = (a.g.toOrderHom t).val - (m + 1) + (m + 1)
  have := gF_le a.g t
  change (a.g.toOrderHom 0).val ≤ _ at this
  change m + 1 ≤ (a.g.toOrderHom 0).val at ha
  omega

/-- A simplex of the point necklace is the base point. -/
lemma eq_map_nα {U : SimplexCategoryᵒᵖ} (a : (neck.{u} (shL [])).obj U) :
    a = (neck.{u} (shL [])).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (nα (shL [])) := by
  refine NSx.ext ?_
  ext t : 3
  apply Fin.ext
  have h1 : (a.g.toOrderHom t).val < 0 + 1 := (a.g.toOrderHom t).isLt
  change (a.g.toOrderHom t).val = 0
  omega

/-- **Maps out of a list necklace agreeing on all beads are equal.** -/
theorem neck_ext (l : List ℕ) (f f' : neck.{u} (shL l) ⟶ X) (h : AgreeB l f f') : f = f' := by
  induction l with
  | nil =>
    ext U a
    refine (congrArg (f.app U) (eq_map_nα a)).trans ?_
    refine Eq.trans ?_ (congrArg (f'.app U) (eq_map_nα a)).symm
    exact (NatTrans.naturality_apply f _ _).trans ((congrArg _ h).trans
      (NatTrans.naturality_apply f' _ _).symm)
  | cons m l ih =>
    have hf := ih _ _ h.2
    ext U a
    by_cases ha : gF a.g < m + 1
    · refine (congrArg (f.app U) (eq_map_headB a ha)).trans ?_
      refine Eq.trans ?_ (congrArg (f'.app U) (eq_map_headB a ha)).symm
      exact (NatTrans.naturality_apply f _ _).trans ((congrArg _ h.1).trans
        (NatTrans.naturality_apply f' _ _).symm)
    · have ha' : m + 1 ≤ gF a.g := by omega
      refine (congrArg (f.app U) (eq_tailIn a ha')).trans ?_
      refine Eq.trans ?_ (congrArg (f'.app U) (eq_tailIn a ha')).symm
      exact congrArg (fun g => g.app U ⟨shift a.g ha', nok_shift a.ok ha'⟩) hf

lemma agreeB_refl (l : List ℕ) (f : neck.{u} (shL l) ⟶ X) : AgreeB l f f := by
  induction l with
  | nil => rfl
  | cons m l ih => exact ⟨rfl, ih _⟩

/-- Bead-by-bead description of the glued map: a map agreeing with the beads is the glued map. -/
def AgreeG (l : List ℕ) (f : neck.{u} (shL l) ⟶ X) (bs : BD X l) : Prop := match l, f, bs with
  | [], _, BD.nil => True
  | m :: l, f, BD.cons σ bs => f.app _ (headB m l) = σ ∧ AgreeG l (tailIn m l ≫ f) bs

lemma agreeB_of_agreeG (l : List ℕ) (f : neck.{u} (shL l) ⟶ X) (bs : BD X l) (x y : X _⦋0⦌)
    (hc : ChS x y bs) (hfx : f.app _ (nα (shL l)) = x) (h : AgreeG l f bs) :
    AgreeB l f (glue bs x y hc) := by
  induction bs generalizing x with
  | nil => exact hfx.trans (glue_α _ x y hc).symm
  | @cons m l σ bs ih =>
    refine ⟨h.1.trans (glue_headB σ bs x y hc).symm, ?_⟩
    rw [glue_tailIn]
    refine ih _ (v1 σ) hc.2 ?_ h.2
    change f.app _ ((tailIn.{u} m l).app _ (nα (shL l))) = _
    rw [← vtx_headB_last, ← h.1]
    exact NatTrans.naturality_apply f _ _

/-- **A map agreeing with the beads of a chain is its glued map.** -/
theorem glue_unique (l : List ℕ) (f : neck.{u} (shL l) ⟶ X) (bs : BD X l) (x y : X _⦋0⦌)
    (hc : ChS x y bs) (hfx : f.app _ (nα (shL l)) = x) (h : AgreeG l f bs) :
    f = glue bs x y hc :=
  neck_ext l _ _ (agreeB_of_agreeG l f bs x y hc hfx h)

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
