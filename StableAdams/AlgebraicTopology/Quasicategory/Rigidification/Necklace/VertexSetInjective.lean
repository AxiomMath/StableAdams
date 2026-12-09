module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.VertexSet
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal words of a necklace are determined by their vertex sets

For a necklace shape `S`, a word `w` of beads of `T = neck S` starting at the position `p` has
vertex sets `VsP p w i` (the start vertex and the images of the `i`-th flag sets of its beads).

* `chain_bounds`, `joints_mem`: the vertex sets of a chain lie between its endpoints and contain
  the joints it passes;
* **`vs_inj`**: a normal word of a necklace is determined by its vertex sets.
-/

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

variable {q : ℕ} {S : NShape}

/-! ### Positions -/

/-- The position of a vertex of a necklace. -/
abbrev pos (v : (neck.{u} S) _⦋0⦌) : Fin (S.N + 1) := v.g.toOrderHom 0

/-- The vertex sets of a word starting at `p`. -/
noncomputable def VsP (p : Fin (S.N + 1)) (w : List (NB (neck.{u} S) q)) (i : Fin (q + 1)) :
    Finset (Fin (S.N + 1)) :=
  insert p (VsA w i)

lemma pos_src (b : NB (neck.{u} S) q) : pos b.src = b.τ.g.toOrderHom 0 := rfl

lemma pos_tgt (b : NB (neck.{u} S) q) : pos b.tgt = b.τ.g.toOrderHom (Fin.last _) := rfl

lemma bv_bounds (b : NB (neck.{u} S) q) (i : Fin (q + 1)) {v : Fin (S.N + 1)} (hv : v ∈ bv b i) :
    b.τ.g.toOrderHom 0 ≤ v ∧ v ≤ b.τ.g.toOrderHom (Fin.last _) := by
  unfold bv at hv
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨b.τ.g.toOrderHom.monotone (Fin.zero_le t), b.τ.g.toOrderHom.monotone (Fin.le_last t)⟩

lemma last_mem_bv (b : NB (neck.{u} S) q) (i : Fin (q + 1)) :
    b.τ.g.toOrderHom (Fin.last _) ∈ bv b i :=
  Finset.mem_image_of_mem _ (b.F.last_mem i)

lemma zero_mem_bv (b : NB (neck.{u} S) q) (i : Fin (q + 1)) : b.τ.g.toOrderHom 0 ∈ bv b i :=
  Finset.mem_image_of_mem _ (b.F.zero_mem i)

/-- **The vertex sets of a chain lie between its endpoints.** -/
lemma chain_bounds (w : List (NB (neck.{u} S) q)) {x y : (neck.{u} S) _⦋0⦌} (hw : Chn x y w)
    (i : Fin (q + 1)) : pos x ≤ pos y ∧ ∀ v ∈ VsA w i, pos x ≤ v ∧ v ≤ pos y :=
  match w, x, y, hw with
  | [], x, y, h => by
    subst h; exact ⟨le_rfl, fun v hv => absurd hv (Finset.notMem_empty _)⟩
  | b :: w, x, y, h => by
    obtain ⟨h1, h2⟩ := chain_bounds w h.2 i
    have hx : pos x = b.τ.g.toOrderHom 0 := by rw [← h.1]; rfl
    have hb0 : b.τ.g.toOrderHom 0 ≤ b.τ.g.toOrderHom (Fin.last _) :=
      b.τ.g.toOrderHom.monotone (Fin.zero_le _)
    refine ⟨by rw [hx]; exact hb0.trans h1, fun v hv => ?_⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨a1, a2⟩ := bv_bounds b i hv
      exact ⟨hx ▸ a1, a2.trans h1⟩
    · obtain ⟨a1, a2⟩ := h2 v hv
      exact ⟨by rw [hx]; exact hb0.trans a1, a2⟩

/-- **The joints between the endpoints of a chain are joints of the chain.** -/
lemma joints_mem (w : List (NB (neck.{u} S) q)) {x y : (neck.{u} S) _⦋0⦌} (hw : Chn x y w)
    (j : Fin (S.N + 1)) (hj : j ∈ S.J) (hj1 : pos x ≤ j) (hj2 : j ≤ pos y) : j ∈ VsP (pos x) w 0 :=
  match w, x, y, hw, hj1, hj2 with
  | [], x, y, h, h1, h2 => by
    subst h
    exact Finset.mem_insert.2 (Or.inl (le_antisymm h2 h1))
  | b :: w, x, y, h, h1, h2 => by
    have hx : pos x = b.τ.g.toOrderHom 0 := by rw [← h.1]; rfl
    have hok := b.τ.ok j hj
    by_cases hjx : j = pos x
    · exact Finset.mem_insert.2 (Or.inl hjx)
    · have hlt : pos x < j := lt_of_le_of_ne h1 (Ne.symm hjx)
      have hge : b.τ.g.toOrderHom (Fin.last _) ≤ j := by
        by_contra hc
        exact hok ⟨hx ▸ hlt, not_le.1 hc⟩
      have := joints_mem w h.2 j hj hge h2
      refine Finset.mem_insert.2 (Or.inr ?_)
      rcases Finset.mem_insert.1 this with he | he
      · exact Finset.mem_union.2 (Or.inl (he ▸ last_mem_bv b 0))
      · exact Finset.mem_union.2 (Or.inr he)

/-! ### Normal words are determined by their vertex sets -/

lemma normal_inj {b : NB (neck.{u} S) q} (hb : b.Normal) : Function.Injective b.τ.g.toOrderHom :=
  inj_of_nonDeg b.τ hb.1

lemma normal_lt {b : NB (neck.{u} S) q} (hb : b.Normal) :
    b.τ.g.toOrderHom 0 < b.τ.g.toOrderHom (Fin.last _) :=
  lt_of_le_of_ne (b.τ.g.toOrderHom.monotone (Fin.zero_le _))
    (fun h => absurd (normal_inj hb h) (by simp [Fin.ext_iff]))

lemma bv_bot {b : NB (neck.{u} S) q} (hb : b.Normal) :
    bv b 0 = {b.τ.g.toOrderHom 0, b.τ.g.toOrderHom (Fin.last _)} := by
  classical
  unfold bv
  change Finset.image _ b.F.bot = _
  rw [hb.2.1, Finset.image_insert, Finset.image_singleton]

lemma bv_top {b : NB (neck.{u} S) q} (hb : b.Normal) :
    bv b (Fin.last q) = Finset.univ.image b.τ.g.toOrderHom := by
  unfold bv
  change Finset.image _ b.F.top = _
  rw [hb.2.2]

/-- The bead's sets are the vertex sets of the word below the end of the bead. -/
lemma bv_eq_filter (b : NB (neck.{u} S) q) (r : List (NB (neck.{u} S) q)) {y : (neck.{u} S) _⦋0⦌}
    (hr : Chn b.tgt y r) (i : Fin (q + 1)) :
    bv b i = (VsP (b.τ.g.toOrderHom 0) (b :: r) i).filter (· ≤ b.τ.g.toOrderHom (Fin.last _)) := by
  classical
  ext v
  simp only [VsP, VsA_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · intro hv
    exact ⟨Or.inr (Or.inl hv), (bv_bounds b i hv).2⟩
  · rintro ⟨hv | hv | hv, hle⟩
    · exact hv ▸ zero_mem_bv b i
    · exact hv
    · have := ((chain_bounds r hr i).2 v hv).1
      rw [pos_tgt] at this
      exact le_antisymm hle this ▸ last_mem_bv b i

lemma tail_eq_filter (b : NB (neck.{u} S) q) (hb : b.Normal) (r : List (NB (neck.{u} S) q))
    {y : (neck.{u} S) _⦋0⦌} (hr : Chn b.tgt y r) (i : Fin (q + 1)) :
    VsP (b.τ.g.toOrderHom (Fin.last _)) r i =
      (VsP (b.τ.g.toOrderHom 0) (b :: r) i).filter (b.τ.g.toOrderHom (Fin.last _) ≤ ·) := by
  classical
  ext v
  simp only [VsP, VsA_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro (rfl | hv)
    · exact ⟨Or.inr (Or.inl (last_mem_bv b i)), le_rfl⟩
    · have := ((chain_bounds r hr i).2 v hv).1
      exact ⟨Or.inr (Or.inr hv), this⟩
  · rintro ⟨hv | hv | hv, hle⟩
    · exact absurd (hv ▸ hle) (not_le.2 (normal_lt hb))
    · exact Or.inl (le_antisymm (bv_bounds b i hv).2 hle)
    · exact Or.inr hv

/-- Injective simplices of a necklace with the same vertex image are equal. -/
lemma nsx_eq_of_range {m m' : ℕ} (a : (neck.{u} S) _⦋m⦌) (a' : (neck.{u} S) _⦋m'⦌)
    (ha : Function.Injective a.g.toOrderHom) (ha' : Function.Injective a'.g.toOrderHom)
    (h : Finset.univ.image a.g.toOrderHom = Finset.univ.image a'.g.toOrderHom) :
    m = m' ∧ HEq a a' := by
  classical
  have hc : m = m' := by
    have e1 := Finset.card_image_of_injective Finset.univ ha
    have e2 := Finset.card_image_of_injective Finset.univ ha'
    rw [h, e2] at e1
    simpa using e1.symm
  subst hc
  refine ⟨rfl, heq_of_eq (NSx.ext ?_)⟩
  set s := Finset.univ.image a.g.toOrderHom with hs
  have hcard : s.card = m + 1 := by rw [hs, Finset.card_image_of_injective _ ha]; simp
  have sm : StrictMono a.g.toOrderHom := a.g.toOrderHom.monotone.strictMono_of_injective ha
  have sm' : StrictMono a'.g.toOrderHom := a'.g.toOrderHom.monotone.strictMono_of_injective ha'
  have e1 := Finset.orderEmbOfFin_unique hcard (f := a.g.toOrderHom)
    (fun t => Finset.mem_image_of_mem _ (Finset.mem_univ t)) sm
  have e2 := Finset.orderEmbOfFin_unique hcard (f := a'.g.toOrderHom)
    (fun t => by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)) sm'
  ext t : 3
  exact (congrFun e1 t).trans (congrFun e2 t).symm

/-- **A normal word of a necklace is determined by its vertex sets.** -/
theorem vs_inj (w w' : List (NB (neck.{u} S) q)) {x y : (neck.{u} S) _⦋0⦌}
    (hnw : ∀ b ∈ w, b.Normal) (hnw' : ∀ b ∈ w', b.Normal) (hcw : Chn x y w) (hcw' : Chn x y w')
    (hvw : ∀ i, VsP (pos x) w i = VsP (pos x) w' i) : w = w' :=
  match w, w', x, y, hnw, hnw', hcw, hcw', hvw with
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], b' :: r', x, y, _, hn', h, h', _ => by
    exfalso
    subst h
    have := (chain_bounds r' h'.2 0).1
    have hx : pos x = b'.τ.g.toOrderHom 0 := by rw [← h'.1]; rfl
    rw [pos_tgt] at this
    exact absurd (lt_of_lt_of_le (normal_lt (hn' b' List.mem_cons_self)) (this.trans hx.le))
      (lt_irrefl _)
  | b :: r, [], x, y, hn, _, h, h', _ => by
    exfalso
    subst h'
    have := (chain_bounds r h.2 0).1
    have hx : pos x = b.τ.g.toOrderHom 0 := by rw [← h.1]; rfl
    rw [pos_tgt] at this
    exact absurd (lt_of_lt_of_le (normal_lt (hn b List.mem_cons_self)) (this.trans hx.le))
      (lt_irrefl _)
  | b :: r, b' :: r', x, y, hn, hn', h, h', hv => by
    classical
    have hb := hn b List.mem_cons_self
    have hb' := hn' b' List.mem_cons_self
    have hx : pos x = b.τ.g.toOrderHom 0 := by rw [← h.1]; rfl
    have hx' : pos x = b'.τ.g.toOrderHom 0 := by rw [← h'.1]; rfl
    -- the ends of the first beads agree
    have hend : ∀ (c : NB (neck.{u} S) q) (rc : List (NB (neck.{u} S) q)) (c' : NB (neck.{u} S) q)
        (rc' : List (NB (neck.{u} S) q)), c.Normal → c'.Normal → Chn c.tgt y rc → Chn c'.tgt y rc' →
        pos x = c.τ.g.toOrderHom 0 → pos x = c'.τ.g.toOrderHom 0 →
        VsP (pos x) (c :: rc) 0 = VsP (pos x) (c' :: rc') 0 →
        c'.τ.g.toOrderHom (Fin.last _) ≤ c.τ.g.toOrderHom (Fin.last _) := by
      intro c rc c' rc' hc hc' hrc hrc' e e' hvs
      have hmem : c.τ.g.toOrderHom (Fin.last _) ∈ VsP (pos x) (c' :: rc') 0 := by
        rw [← hvs]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (last_mem_bv c 0))
      rcases Finset.mem_insert.1 hmem with h1 | h1
      · exact absurd (h1 ▸ e ▸ normal_lt hc) (lt_irrefl _)
      rcases Finset.mem_union.1 h1 with h2 | h2
      · rw [bv_bot hc', Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h3 | h3
        · exact absurd (h3 ▸ e' ▸ e ▸ normal_lt hc) (lt_irrefl _)
        · exact h3.symm.le
      · exact ((chain_bounds rc' hrc' 0).2 _ h2).1
    have he := le_antisymm (hend b' r' b r hb' hb h'.2 h.2 hx' hx (hv 0).symm)
      (hend b r b' r' hb hb' h.2 h'.2 hx hx' (hv 0))
    -- the first beads agree
    have hbv : ∀ i, bv b i = bv b' i := fun i => by
      rw [bv_eq_filter b r h.2 i, bv_eq_filter b' r' h'.2 i, ← hx, ← hx', hv i, he]
    have hτ := nsx_eq_of_range b.τ b'.τ (normal_inj hb) (normal_inj hb')
      (by rw [← bv_top hb, ← bv_top hb', hbv])
    obtain ⟨bm, bτ, bF⟩ := b
    obtain ⟨bm', bτ', bF'⟩ := b'
    obtain ⟨hm, hτ'⟩ := hτ
    simp only [Nat.add_right_cancel_iff] at hm
    subst hm
    obtain rfl := eq_of_heq hτ'
    have hF : bF = bF' := by
      refine Fl.ext' (funext fun i => Finset.ext fun t => ?_)
      have e := hbv i
      unfold bv at e
      constructor
      · intro ht
        have : bτ.g.toOrderHom t ∈ Finset.image bτ.g.toOrderHom (bF'.S i) := by
          rw [← e]; exact Finset.mem_image_of_mem _ ht
        obtain ⟨t', ht', htt'⟩ := Finset.mem_image.1 this
        exact normal_inj hb htt' ▸ ht'
      · intro ht
        have : bτ.g.toOrderHom t ∈ Finset.image bτ.g.toOrderHom (bF.S i) := by
          rw [e]; exact Finset.mem_image_of_mem _ ht
        obtain ⟨t', ht', htt'⟩ := Finset.mem_image.1 this
        exact normal_inj hb htt' ▸ ht'
    subst hF
    congr 1
    refine vs_inj r r' (fun c hc => hn c (List.mem_cons_of_mem _ hc))
      (fun c hc => hn' c (List.mem_cons_of_mem _ hc)) h.2 h'.2 fun i => ?_
    change VsP (bτ.g.toOrderHom (Fin.last _)) r i = VsP (bτ.g.toOrderHom (Fin.last _)) r' i
    rw [tail_eq_filter ⟨bm, bτ, bF⟩ hb r h.2 i, tail_eq_filter ⟨bm, bτ, bF⟩ hb' r' h'.2 i]
    change Finset.filter _ (VsP (bτ.g.toOrderHom 0) _ i) = Finset.filter _ (VsP (bτ.g.toOrderHom 0) _ i)
    rw [← hx, hv i]

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
