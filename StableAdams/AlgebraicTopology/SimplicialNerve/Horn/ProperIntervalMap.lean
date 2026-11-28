module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerIntervalMap
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Horns in the coherent nerve: the proper interval maps

The canonical interval maps of an inner horn satisfy the composition and identity laws of compatible
cube families; the proper interval maps are those computed in the faces `δ_0` or `δ_m`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

lemma eId_eqToHom {x y : O} (e : x = y) :
    eId SSet.{v} x ≫ eqToHom (by rw [e]) = eId SSet.{v} y := by
  subst e; simp

lemma eComp_eqToHom {x x' y y' z z' : O} (ex : x = x') (ey : y = y') (ez : z = z') :
    eComp SSet.{v} x y z ≫ eqToHom (by rw [ex, ez]) =
      (eqToHom (by rw [ex, ey]) ⊗ₘ eqToHom (by rw [ey, ez])) ≫ eComp SSet.{v} x' y' z' := by
  subst ex ey ez; simp

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

/-- Reading coordinates commutes with the positive faces. -/
lemma glue_rxG {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hm : StrictMono φ.toOrderHom) (a c b : Fin (n + 3))
    (a' c' b' : Fin (q + 1)) (ha : φ.toOrderHom a' = a) (hc : φ.toOrderHom c' = c) (hb : φ.toOrderHom b' = b) :
    glue (ULift.up.{v} a) (ULift.up c) (ULift.up b) ≫ rxG φ hm a b a' b' ha hb =
      (rxG φ hm a c a' c' ha hc ⊗ₘ rxG φ hm c b c' b' hc hb) ≫ glue (ULift.up a') (ULift.up c') (ULift.up b') := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun xy => ?_)
  change cv _ = cv _
  funext s
  have key : ∀ s : Fin (q + 1), (φ.toOrderHom s < c ↔ s < c') ∧ (c < φ.toOrderHom s ↔ c' < s) := fun s => by
    rw [← hc]; exact ⟨hm.lt_iff_lt, hm.lt_iff_lt⟩
  change (if h : ULift.up.{v} (φ.toOrderHom s.1.down) < ULift.up c then _ else
      if h' : ULift.up.{v} c < ULift.up (φ.toOrderHom s.1.down) then _ else cst 1 U) =
    (if h : s.1 < ULift.up.{v} c' then _ else if h' : ULift.up.{v} c' < s.1 then _ else cst 1 U)
  by_cases h1 : s.1.down < c'
  · rw [dite_eq_left (show ULift.up.{v} (φ.toOrderHom s.1.down) < ULift.up c from (key _).1.2 h1),
      dite_eq_left (show s.1 < ULift.up.{v} c' from h1)]
    rfl
  · rw [dite_eq_right (show ¬ ULift.up.{v} (φ.toOrderHom s.1.down) < ULift.up c from fun e => h1 ((key _).1.1 e)),
      dite_eq_right (show ¬ s.1 < ULift.up.{v} c' from h1)]
    by_cases h2 : c' < s.1.down
    · rw [dite_eq_left (show ULift.up.{v} c < ULift.up (φ.toOrderHom s.1.down) from (key _).2.2 h2),
        dite_eq_left (show ULift.up.{v} c' < s.1 from h2)]
      rfl
    · rw [dite_eq_right (show ¬ ULift.up.{v} c < ULift.up (φ.toOrderHom s.1.down) from fun e => h2 ((key _).2.1 e)),
        dite_eq_right (show ¬ ULift.up.{v} c' < s.1 from h2)]

/-- **Composition law** of the canonical interval maps in one horn simplex. -/
lemma canG_comp {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (hm : StrictMono φ.toOrderHom) (a c b : Fin (n + 3))
    (a' c' b' : Fin (q + 1)) (ha : φ.toOrderHom a' = a) (hc : φ.toOrderHom c' = c) (hb : φ.toOrderHom b' = b)
    (h₁ : a' ≤ c') (h₂ : c' ≤ b') :
    glue (ULift.up.{v} a) (ULift.up c) (ULift.up b) ≫ canG h hv φ hφ hm a b a' b' ha hb (h₁.trans h₂) =
      (canG h hv φ hφ hm a c a' c' ha hc h₁ ⊗ₘ canG h hv φ hφ hm c b c' b' hc hb h₂) ≫
        eComp SSet.{v} (xo h hv a) (xo h hv c) (xo h hv b) := by
  unfold canG
  rw [← Category.assoc, glue_rxG φ hm a c b a' c' b' ha hc hb, Category.assoc, ← Category.assoc (glue _ _ _),
    cf_comp h hv φ hφ ⟨ULift.up a'⟩ ⟨ULift.up c'⟩ ⟨ULift.up b'⟩ h₁ h₂, Category.assoc,
    eComp_eqToHom (congrArg (xo h hv) ha) (congrArg (xo h hv) hc) (congrArg (xo h hv) hb)]
  simp only [← Category.assoc, tensorHom_comp_tensorHom]

/-- **Identity law** of the canonical interval maps. -/
lemma canG_id {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (hm : StrictMono φ.toOrderHom) (a : Fin (n + 3))
    (a' : Fin (q + 1)) (ha : φ.toOrderHom a' = a) :
    canG h hv φ hφ hm a a a' a' ha ha le_rfl = toUnit _ ≫ eId SSet.{v} (xo h hv a) := by
  unfold canG
  rw [cf_id, ← Category.assoc, ← Category.assoc, toUnit_unique (rxG φ hm a a a' a' ha ha ≫ toUnit _) (toUnit _),
    Category.assoc, eId_eqToHom (congrArg (xo h hv) ha)]

/-! ### The proper interval maps -/

/-- Proper intervals: all but `[0, m]`. -/
def Proper (a b : Fin (n + 3)) : Prop := ¬ (a = 0 ∧ b = Fin.last (n + 2))

/-- The face computing a proper interval starting at `a`: `δ_0` if `a ≠ 0`, else `δ_m`. -/
def j₀ (a : Fin (n + 3)) : Fin (n + 3) := if a = 0 then Fin.last (n + 2) else 0

include hk0 hkm in
lemma j₀_ne_k (a : Fin (n + 3)) : j₀ a ≠ k := by
  unfold j₀; split_ifs
  · exact (ne_of_lt hkm).symm
  · exact (ne_of_lt hk0)

lemma ne_j₀_left (a : Fin (n + 3)) : a ≠ j₀ a := by
  unfold j₀; split_ifs with ha
  · rw [ha]; exact (Fin.last_pos).ne
  · exact ha

lemma ne_j₀_right {a b : Fin (n + 3)} (hab : a ≤ b) (hp : Proper a b) : b ≠ j₀ a := by
  unfold j₀; split_ifs with ha
  · exact fun e => hp ⟨ha, e⟩
  · rintro rfl; exact ha (le_antisymm hab (Fin.zero_le _))

lemma j₀_not_inside (a b : Fin (n + 3)) : ¬ (a < j₀ a ∧ j₀ a < b) := by
  unfold j₀; split_ifs
  · exact fun hh => absurd hh.2 (not_lt.2 (Fin.le_last _))
  · exact fun hh => absurd hh.1 (not_lt.2 (Fin.zero_le _))

/-- A preimage under the face map. -/
noncomputable def pre (j x : Fin (n + 3)) (hx : x ≠ j) : Fin (n + 2) := (Fin.exists_succAbove_eq hx).choose

lemma pre_spec (j x : Fin (n + 3)) (hx : x ≠ j) : j.succAbove (pre j x hx) = x :=
  (Fin.exists_succAbove_eq hx).choose_spec

lemma pre_le (j x y : Fin (n + 3)) (hx : x ≠ j) (hy : y ≠ j) (hxy : x ≤ y) : pre j x hx ≤ pre j y hy :=
  (Fin.strictMono_succAbove j).le_iff_le.1 (by rw [pre_spec, pre_spec]; exact hxy)

/-- **The proper interval map** `f_{ab}` of the horn. -/
noncomputable def fP (a b : Fin (n + 3)) (hab : a ≤ b) (hp : Proper a b) :
    Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h (adm_const hk0 hkm) a) (xo h (adm_const hk0 hkm) b) :=
  canG h (adm_const hk0 hkm) (SimplexCategory.δ (j₀ a)) (adm_δ _ (j₀_ne_k hk0 hkm a)) (strictMono_δ _) a b
    (pre (j₀ a) a (ne_j₀_left a)) (pre (j₀ a) b (ne_j₀_right hab hp)) (pre_spec _ _ _) (pre_spec _ _ _)
    (pre_le _ _ _ _ _ hab)

/-- The proper interval map is computed in any included face containing the interval. -/
lemma fP_eq (a b : Fin (n + 3)) (hab : a ≤ b) (hp : Proper a b) (j : Fin (n + 3)) (hj : j ≠ k)
    (hjin : ¬ (a < j ∧ j < b)) (a' b' : Fin (n + 2)) (ha : j.succAbove a' = a) (hb : j.succAbove b' = b)
    (hab' : a' ≤ b') :
    fP h hk0 hkm a b hab hp = canG h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j hj) (strictMono_δ j) a b a' b' ha hb hab' :=
  canG_face_indep h (adm_const hk0 hkm) _ _ (j₀_ne_k hk0 hkm a) hj a b (j₀_not_inside a b) hjin _ _ a' b' _ _ ha hb _ hab'

lemma fP_id (a : Fin (n + 3)) (hp : Proper a a) : fP h hk0 hkm a a le_rfl hp = toUnit _ ≫ eId SSet.{v} (xo h (adm_const hk0 hkm) a) :=
  canG_id h (adm_const hk0 hkm) _ _ _ a _ _

lemma proper_left {a c b : Fin (n + 3)} (h₂ : c ≤ b) (hp : Proper a b) : Proper a c :=
  fun hh => hp ⟨hh.1, le_antisymm (Fin.le_last _) (hh.2 ▸ h₂)⟩

lemma proper_right {a c b : Fin (n + 3)} (h₁ : a ≤ c) (hp : Proper a b) : Proper c b :=
  fun hh => hp ⟨le_antisymm (hh.1 ▸ h₁) (Fin.zero_le _), hh.2⟩

/-- **Composition law** of the proper interval maps. -/
lemma fP_comp (a c b : Fin (n + 3)) (h₁ : a ≤ c) (h₂ : c ≤ b) (hp : Proper a b) :
    glue (ULift.up.{v} a) (ULift.up c) (ULift.up b) ≫ fP h hk0 hkm a b (h₁.trans h₂) hp =
      (fP h hk0 hkm a c h₁ (proper_left h₂ hp) ⊗ₘ fP h hk0 hkm c b h₂ (proper_right h₁ hp)) ≫
        eComp SSet.{v} (xo h (adm_const hk0 hkm) a) (xo h (adm_const hk0 hkm) c) (xo h (adm_const hk0 hkm) b) := by
  have hc : c ≠ j₀ a := ne_j₀_right h₁ (proper_left h₂ hp)
  rw [fP_eq h hk0 hkm c b h₂ (proper_right h₁ hp) (j₀ a) (j₀_ne_k hk0 hkm a)
    (fun hh => j₀_not_inside a b ⟨lt_of_le_of_lt h₁ hh.1, hh.2⟩) (pre (j₀ a) c hc) (pre (j₀ a) b (ne_j₀_right (h₁.trans h₂) hp))
    (pre_spec _ _ _) (pre_spec _ _ _) (pre_le _ _ _ _ _ h₂)]
  exact canG_comp h (adm_const hk0 hkm) _ _ _ a c b _ _ _ (pre_spec _ _ _) (pre_spec _ _ _) (pre_spec _ _ _)
    (pre_le _ _ _ _ _ h₁) (pre_le _ _ _ _ _ h₂)

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
