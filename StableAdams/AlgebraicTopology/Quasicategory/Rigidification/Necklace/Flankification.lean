module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.OfWord
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Flankification of a flagged necklace

For a flagged necklace `P = (t : T → K, z)` and a word `v` in `T` from `α` to `ω`, `fnOver P v` is
the flagged necklace of the word, mapped to `K` through `T`; its glued map `T_v → T` is a morphism
`fnOver P v ⟶ (t, rz v)` (`fnOverι`). With `v` the normal form of `z`, this is the
**flankification** `flank P`, with its natural map `flankι P : flank P ⟶ P`
(the inclusion of the subnecklace on `U₀` and `U_q`); its value is the value of `P`.
-/

open CategoryTheory Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open Simplicial
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

variable {K : SSet.{u}} {q : ℕ} {x y : K _⦋0⦌}

/-- The flagged necklace of a word `v` in the necklace of `P`, mapped to `K` through `P`. -/
noncomputable def fnOver (A : NecO K x y) (v : List (NB (neck.{u} A.S) q))
    (hv : Chn (nα A.S) (nω A.S) v) : FN K q x y where
  A := ⟨shL (wd v), glue (wS v) _ _ (chS_of_chn v hv) ≫ A.t, by
      change A.t.app _ ((glue (wS v) _ _ (chS_of_chn v hv)).app _ _) = x
      rw [glue_α]; exact A.hx, by
      change A.t.app _ ((glue (wS v) _ _ (chS_of_chn v hv)).app _ _) = y
      rw [glue_ω]; exact A.hy⟩
  z := rz (nw.{u} v) _ _ (chn_nw v)

/-- The glued map of `v` as a necklace map `fnOver P v ⟶ P`. -/
noncomputable def fnOverHom (A : NecO K x y) (v : List (NB (neck.{u} A.S) q))
    (hv : Chn (nα A.S) (nω A.S) v) : (fnOver A v hv).A ⟶ A :=
  ⟨glue (wS v) _ _ (chS_of_chn v hv), glue_α _ _ _ _, glue_ω _ _ _ _, rfl⟩

lemma necRH_fnOverHom (A : NecO K x y) (v : List (NB (neck.{u} A.S) q))
    (hv : Chn (nα A.S) (nω A.S) v) :
    (necRH (fnOverHom A v hv)).app _ (fnOver A v hv).z = rz v _ _ hv :=
  fnVal_fnOf (K := neck.{u} A.S) v hv

/-- The normal word of the flag of a flagged necklace. -/
noncomputable def fnNF (P : FN K q x y) : NWord (K := neck.{u} P.A.S) q (nα P.A.S) (nω P.A.S) :=
  (nfEquiv q _ _).symm P.z

lemma rz_fnNF (P : FN K q x y) : rz (fnNF P).1 _ _ (fnNF P).2.2 = P.z :=
  (nfEquiv q _ _).apply_symm_apply P.z

/-- **The flankification** of a flagged necklace. -/
noncomputable def flank (P : FN K q x y) : FN K q x y := fnOver P.A (fnNF P).1 (fnNF P).2.2

/-- **The flankification map** `flank P ⟶ P`. -/
noncomputable def flankι (P : FN K q x y) : flank P ⟶ P :=
  ⟨fnOverHom P.A (fnNF P).1 (fnNF P).2.2,
    (necRH_fnOverHom P.A (fnNF P).1 (fnNF P).2.2).trans (rz_fnNF P)⟩

/-- Flankification preserves the value. -/
lemma fnVal_flank (P : FN K q x y) : fnVal (flank P) = fnVal P := fnVal_hom (flankι P)

/-- The normal word of the flankification: its normal form is the bead word of the necklace of
the normal word (the flag is flanked). -/
lemma flank_z (P : FN K q x y) :
    (flank P).z = rz (nw.{u} (fnNF P).1) _ _ (chn_nw (fnNF P).1) := rfl

/-! ### Injective simplices of necklaces are nondegenerate; flanked bead words are normal -/

/-- **An injective simplex of a necklace is nondegenerate.** -/
lemma nonDeg_of_inj {S : NShape} {k : ℕ} (a : (neck.{u} S) _⦋k⦌)
    (h : Function.Injective a.g.toOrderHom) : a ∈ (neck.{u} S).nonDegenerate k := by
  rintro ⟨r, hr, f, b, hb⟩
  have hg : a.g = f ≫ b.g := by rw [← hb]; rfl
  have hf : Function.Injective f.toOrderHom := fun s t hst => h (by
    rw [hg]; change b.g.toOrderHom (f.toOrderHom s) = b.g.toOrderHom (f.toOrderHom t); rw [hst])
  have := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_fin] at this
  omega

lemma headB_inj (m : ℕ) (l : List ℕ) : Function.Injective (headB.{u} m l).g.toOrderHom :=
  fun s t h => Fin.ext (by
    have := congrArg Fin.val h
    exact this)

lemma tailIn_inj {m : ℕ} {l : List ℕ} {k : ℕ} (a : (neck.{u} (shL l)) _⦋k⦌)
    (h : Function.Injective a.g.toOrderHom) :
    Function.Injective ((tailIn.{u} m l).app _ a).g.toOrderHom := fun s t hst => h (Fin.ext (by
  have := congrArg Fin.val hst
  change (a.g.toOrderHom s).val + (m + 1) = (a.g.toOrderHom t).val + (m + 1) at this
  omega))

/-- The bead simplices of a word necklace are injective. -/
lemma nw_inj (w : List (NB K q)) : ∀ b ∈ nw.{u} w, Function.Injective b.τ.g.toOrderHom := by
  induction w with
  | nil => intro b hb; exact absurd hb List.not_mem_nil
  | cons c w ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact headB_inj c.m (wd w)
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact tailIn_inj b'.τ (ih b' hb')

/-- The flags of the bead word are those of the word. -/
lemma nw_flags (w : List (NB K q)) : ∀ b ∈ nw.{u} w, ∃ c ∈ w, b.m = c.m ∧ HEq b.F c.F := by
  induction w with
  | nil => intro b hb; exact absurd hb List.not_mem_nil
  | cons c w ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨c, List.mem_cons_self, rfl, HEq.rfl⟩
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      obtain ⟨c', hc', h1, h2⟩ := ih b' hb'
      exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-- A word whose flags are all flanked. -/
def Flanked (w : List (NB K q)) : Prop :=
  ∀ c ∈ w, c.F.bot = {0, Fin.last (c.m + 1)} ∧ c.F.top = Finset.univ

/-- **The bead word of a flanked word is normal.** -/
theorem nw_normal (w : List (NB K q)) (hw : Flanked w) : ∀ b ∈ nw.{u} w, b.Normal := by
  intro b hb
  obtain ⟨c, hc, h1, h2⟩ := nw_flags w b hb
  refine ⟨nonDeg_of_inj b.τ (nw_inj w b hb), ?_⟩
  obtain ⟨bm, bτ, bF⟩ := b
  obtain ⟨cm, cτ, cF⟩ := c
  simp only at h1 h2
  subst h1
  cases h2
  exact hw _ hc

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
