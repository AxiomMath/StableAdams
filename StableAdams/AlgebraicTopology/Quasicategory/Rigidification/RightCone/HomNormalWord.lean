module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.NormalWord
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Normal words of the rigidified right cone

In the model
(`RigidificationAdjunction.Rig`, `RigidificationNormalForm` normal form) the `q`-simplices of `𝔖Rⁿ(r0, r1)` are the normal words from
the base point to the tip. Every nondegenerate simplex of `Rⁿ` of positive dimension is a tip map
`J ∪ {tip}` whose last vertex is the tip, so a normal word is a single bead: a nonempty `J ⊆ [n]`
together with a flanked flag on `J ∪ {tip}`. Removing the tip gives a positive normal flag
`B₀ = {min J} ⊆ ⋯ ⊆ B_q = J` (`StableAdams.SectionedFibrationClassification.Pinched.Flag`), and conversely.

* `beadD B`: the bead of a positive normal flag; `beadD_normal`, `wD`;
* `exB_beadD`: the flag is recovered from the bead; `nword_eq`: every normal word is `wD B`.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.SectionedFibrationClassification.Pinched StableAdams.SectionedFibrationClassification.CoherentMapRes

/-! ### Order embeddings with prescribed degree -/

section Emb

variable {N : ℕ}

/-- The increasing enumeration `⦋d⦌ ⟶ ⦋N⦌` of a finset with `d + 1` elements. -/
noncomputable def emb (W : Finset (Fin (N + 1))) (d : ℕ) (h : W.card = d + 1) : ⦋d⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom ⟨W.orderEmbOfFin h, (W.orderEmbOfFin h).monotone⟩

variable (W : Finset (Fin (N + 1))) (d : ℕ) (h : W.card = d + 1)

lemma emb_apply (t : Fin (d + 1)) : (emb W d h).toOrderHom t = W.orderEmbOfFin h t := rfl

lemma emb_mem (t : Fin (d + 1)) : (emb W d h).toOrderHom t ∈ W :=
  Finset.orderEmbOfFin_mem W h t

lemma emb_surj {y : Fin (N + 1)} (hy : y ∈ W) : ∃ t, (emb W d h).toOrderHom t = y := by
  have : y ∈ Set.range (W.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht⟩

lemma emb_strictMono : StrictMono (emb W d h).toOrderHom := (W.orderEmbOfFin h).strictMono

lemma emb_inj : Function.Injective (emb W d h).toOrderHom := (emb_strictMono W d h).injective

instance emb_mono : Mono (emb W d h) :=
  SimplexCategory.mono_iff_injective.2 (emb_inj W d h)

lemma emb_zero : (emb W d h).toOrderHom 0 = W.min' (Finset.card_pos.1 (by omega)) := by
  rw [emb_apply]
  exact (congrArg _ (Fin.ext rfl)).trans (Finset.orderEmbOfFin_zero h (by omega))

lemma emb_last : (emb W d h).toOrderHom (Fin.last d) = W.max' (Finset.card_pos.1 (by omega)) := by
  rw [emb_apply]
  exact (congrArg _ (Fin.ext (by simp))).trans (Finset.orderEmbOfFin_last h (by omega))

/-- A mono with values in `W` is the enumeration of `W`. -/
lemma emb_unique (f : ⦋d⦌ ⟶ ⦋N⦌) [Mono f] (hf : ∀ t, f.toOrderHom t ∈ W) : f = emb W d h := by
  ext t : 3
  have hsm : StrictMono f.toOrderHom :=
    f.toOrderHom.monotone.strictMono_of_injective (SimplexCategory.mono_iff_injective.1 inferInstance)
  exact congrFun (Finset.orderEmbOfFin_unique h hf hsm) t

end Emb

/-! ### Vertex sets of positive normal flags -/

variable {n q : ℕ}

/-- `[n] ⊆ [n + 1]`. -/
def cs (x : Lb.{u} n) : Fin (n + 2) := x.down.castSucc

lemma cs_injective : Function.Injective (cs.{u} (n := n)) := fun x y h =>
  ULift.ext (Fin.castSucc_injective _ h)

lemma cs_ne_last (x : Lb.{u} n) : cs x ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _

lemma cs_le_cs {x y : Lb.{u} n} : cs x ≤ cs y ↔ x ≤ y := Fin.castSucc_le_castSucc_iff

/-- The vertex set `B_t ∪ {tip} ⊆ [n + 1]`. -/
noncomputable def Vt (B : Flag (Lb.{u} n) q) (t : Fin (q + 1)) : Finset (Fin (n + 2)) := by
  classical
  exact insert (Fin.last _) ((B.B t).image cs)

lemma mem_Vt (B : Flag (Lb.{u} n) q) (t : Fin (q + 1)) (y : Fin (n + 2)) :
    y ∈ Vt B t ↔ y = Fin.last _ ∨ ∃ x ∈ B.B t, cs x = y := by
  classical
  unfold Vt
  rw [Finset.mem_insert, Finset.mem_image]

lemma cs_mem_Vt (B : Flag (Lb.{u} n) q) (t : Fin (q + 1)) (x : Lb.{u} n) :
    cs x ∈ Vt B t ↔ x ∈ B.B t := by
  rw [mem_Vt]
  constructor
  · rintro (h | ⟨x', hx', h⟩)
    · exact absurd h (cs_ne_last x)
    · exact cs_injective h ▸ hx'
  · exact fun h => Or.inr ⟨x, h, rfl⟩

lemma last_mem_Vt (B : Flag (Lb.{u} n) q) (t : Fin (q + 1)) : Fin.last _ ∈ Vt B t :=
  (mem_Vt B t _).2 (Or.inl rfl)

lemma Vt_mono (B : Flag (Lb.{u} n) q) {s t : Fin (q + 1)} (h : s ≤ t) : Vt B s ⊆ Vt B t := by
  intro y hy
  rw [mem_Vt] at hy ⊢
  rcases hy with hy | ⟨x, hx, rfl⟩
  · exact Or.inl hy
  · exact Or.inr ⟨x, B.mono h hx, rfl⟩

lemma card_Vt (B : Flag (Lb.{u} n) q) (t : Fin (q + 1)) : (Vt B t).card = (B.B t).card + 1 := by
  classical
  unfold Vt
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ cs_injective]
  rw [Finset.mem_image]
  rintro ⟨x, -, hx⟩
  exact cs_ne_last x hx

lemma min_Vt (B : Flag (Lb.{u} n) q) (t : Fin (q + 1)) (hne) : (Vt B t).min' hne = cs B.r := by
  refine le_antisymm (Finset.min'_le _ _ ((cs_mem_Vt B t _).2 (B.r_mem t))) ?_
  refine Finset.le_min' _ _ _ fun y hy => ?_
  rcases (mem_Vt B t y).1 hy with rfl | ⟨x, hx, rfl⟩
  · exact Fin.le_last _
  · exact cs_le_cs.2 (B.ge t x hx)

lemma max_Vt (B : Flag (Lb.{u} n) q) (t : Fin (q + 1)) (hne) : (Vt B t).max' hne = Fin.last _ :=
  le_antisymm (Fin.le_last _) (Finset.le_max' _ _ (last_mem_Vt B t))

/-- **Vertex sets of the pinched restriction.** -/
lemma mem_Vt_restrict (B : Flag (Lb.{u} n) q) {k : ℕ} (φ : Fin (k + 1) →o Fin (q + 1))
    (t : Fin (k + 1)) (y : Fin (n + 2)) :
    y ∈ Vt (B.restrict φ) t ↔ y ∈ Vt B (φ t) ∧ cs (B.restrict φ).r ≤ y := by
  constructor
  · intro hy
    rcases (mem_Vt _ t y).1 hy with rfl | ⟨x, hx, rfl⟩
    · exact ⟨last_mem_Vt _ _, Fin.le_last _⟩
    · exact ⟨(cs_mem_Vt _ _ _).2 (Flag.restrict_subset _ _ _ hx), cs_le_cs.2 ((B.restrict φ).ge t x hx)⟩
  · rintro ⟨hy, hle⟩
    rcases (mem_Vt _ _ y).1 hy with rfl | ⟨x, hx, rfl⟩
    · exact last_mem_Vt _ _
    · exact (cs_mem_Vt _ _ _).2 (Flag.mem_restrict.2 ⟨hx, cs_le_cs.1 hle⟩)

/-! ### The bead of a positive normal flag -/

section Bead

variable (B : Flag (Lb.{u} n) q) (m : ℕ) (hm : (B.B (Fin.last q)).card = m + 1)
include hm

lemma card_VtL : (Vt B (Fin.last q)).card = m + 1 + 1 := by rw [card_Vt, hm]

/-- The simplex map `[m + 1] ≅ B_q ∪ {tip} ⊆ [n + 1]`. -/
noncomputable def gB : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := emb (Vt B (Fin.last q)) (m + 1) (card_VtL B m hm)

lemma gB_mem (s : Fin (m + 2)) : (gB B m hm).toOrderHom s ∈ Vt B (Fin.last q) := emb_mem _ _ _ s

lemma gB_last : (gB B m hm).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) := by
  unfold gB; rw [emb_last, max_Vt]

lemma gB_zero : (gB B m hm).toOrderHom 0 = cs B.r := by
  unfold gB; rw [emb_zero, min_Vt]

lemma gB_inj : Function.Injective (gB B m hm).toOrderHom := emb_inj _ _ _

lemma gB_surj {y : Fin (n + 2)} (hy : y ∈ Vt B (Fin.last q)) : ∃ s, (gB B m hm).toOrderHom s = y :=
  emb_surj _ _ _ hy

/-- The flanked flag `U_t = gB⁻¹(B_t ∪ {tip})`. -/
noncomputable def flD : Fl (m + 1) q := by
  classical
  exact
  { S := fun t => Finset.univ.filter fun s => (gB B m hm).toOrderHom s ∈ Vt B t
    mono := fun s t hst x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Vt_mono B hst hx
    h0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [gB_zero, cs_mem_Vt]; exact B.r_mem 0
    hl := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [gB_last]; exact last_mem_Vt B 0 }

lemma mem_flD (t : Fin (q + 1)) (s : Fin (m + 2)) :
    s ∈ (flD B m hm).S t ↔ (gB B m hm).toOrderHom s ∈ Vt B t := by
  classical
  unfold flD
  simp

/-- **The bead of a positive normal flag.** -/
noncomputable def beadD : NB (RC.{u} n) q :=
  ⟨m, ts (gB B m hm) (gB_last B m hm), flD B m hm⟩

lemma beadD_normal : (beadD B m hm).Normal := by
  refine ⟨(ts_nonDeg_iff _ _).2 (gB_inj B m hm), ?_, ?_⟩
  · change (flD B m hm).S 0 = ({0, Fin.last (m + 1)} : Finset (Fin (m + 2)))
    ext s
    rw [mem_flD, mem_Vt, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · right; exact gB_inj B m hm (h.trans (gB_last B m hm).symm)
      · left
        rw [B.B0, Finset.mem_singleton] at hx
        subst hx
        exact gB_inj B m hm (h.symm.trans (gB_zero B m hm).symm)
    · rintro (rfl | rfl)
      · exact Or.inr ⟨B.r, by rw [B.B0]; exact Finset.mem_singleton_self _, (gB_zero B m hm).symm⟩
      · exact Or.inl (gB_last B m hm)
  · change (flD B m hm).S (Fin.last q) = Finset.univ
    ext s
    simp only [Finset.mem_univ, iff_true]
    rw [mem_flD]
    exact gB_mem B m hm s

lemma beadD_src : (beadD B m hm).src = r0 n := by
  refine vtx_ts_base _ _ _ ?_
  change (gB B m hm).toOrderHom 0 ≠ _
  rw [gB_zero]; exact cs_ne_last _

lemma beadD_tgt : (beadD B m hm).tgt = r1 n := vtx_ts_tip _ _ _ (gB_last B m hm)

/-- **The normal word of a positive normal flag.** -/
noncomputable def wD : NWord (K := RC.{u} n) q (r0 n) (r1 n) :=
  ⟨[beadD B m hm], fun b hb => (List.mem_singleton.1 hb) ▸ beadD_normal B m hm,
    ⟨beadD_src B m hm, beadD_tgt B m hm⟩⟩

omit hm in
lemma wD_congr {m m' : ℕ} (h : m = m') (hm hm') : wD B m hm = wD B m' hm' := by subst h; rfl

end Bead

/-- The canonical degree. -/
abbrev mB (B : Flag (Lb.{u} n) q) : ℕ := (B.B (Fin.last q)).card - 1

lemma hmB (B : Flag (Lb.{u} n) q) : (B.B (Fin.last q)).card = mB B + 1 := by
  have := (B.nonempty (Fin.last q)).card_pos
  unfold mB
  omega

/-! ### Recovering the flag from a bead -/

open Classical in
/-- The `t`-th vertex set of a bead, read in `[n]`. -/
noncomputable def exB (b : NB (RC.{u} n) q) (t : Fin (q + 1)) : Finset (Lb.{u} n) :=
  Finset.univ.filter fun x => ∃ s ∈ b.F.S t, ∃ (g : ⦋b.m + 1⦌ ⟶ ⦋n + 1⦌)
    (hg : g.toOrderHom (Fin.last _) = Fin.last (n + 1)), b.τ = ts g hg ∧ g.toOrderHom s = cs x

lemma mem_exB_ts {m : ℕ} (g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) (hg) (F : Fl (m + 1) q) (t : Fin (q + 1))
    (x : Lb.{u} n) :
    x ∈ exB (⟨m, ts g hg, F⟩ : NB (RC.{u} n) q) t ↔ ∃ s ∈ F.S t, g.toOrderHom s = cs x := by
  classical
  unfold exB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, g', hg', he, hx⟩
    exact ⟨s, hs, (ts_inj he) ▸ hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, g, hg, rfl, hx⟩

lemma exB_beadD (B : Flag (Lb.{u} n) q) (m : ℕ) (hm : (B.B (Fin.last q)).card = m + 1)
    (t : Fin (q + 1)) : exB (beadD B m hm) t = B.B t := by
  ext x
  change x ∈ exB (⟨m, ts (gB B m hm) (gB_last B m hm), flD B m hm⟩ : NB (RC.{u} n) q) t ↔ _
  rw [mem_exB_ts]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [mem_flD, hx, cs_mem_Vt] at hs
    exact hs
  · intro hx
    obtain ⟨s, hs⟩ := gB_surj B m hm ((cs_mem_Vt B _ _).2 (B.mono (Fin.le_last t) hx))
    exact ⟨s, by rw [mem_flD, hs, cs_mem_Vt]; exact hx, hs⟩

lemma wD_inj {B B' : Flag (Lb.{u} n) q}
    (h : wD B (mB B) (hmB B) = wD B' (mB B') (hmB B')) : B = B' := by
  have h1 := congrArg Subtype.val h
  change [beadD B _ _] = [beadD B' _ _] at h1
  have h2 := List.singleton_inj.1 h1
  refine Flag.ext' (funext fun t => ?_)
  rw [← exB_beadD B _ (hmB B) t, ← exB_beadD B' _ (hmB B') t, h2]

/-! ### Every normal word from the base to the tip is a single bead -/

lemma bead_ts (b : NB (RC.{u} n) q) (hb : b.Normal) :
    ∃ (g : ⦋b.m + 1⦌ ⟶ ⦋n + 1⦌) (hg : _), b.τ = ts g hg ∧ Function.Injective g.toOrderHom := by
  rcases cases_simplex b.τ with h | ⟨g, hg, h⟩
  · exact absurd (h ▸ hb.1) (not_nonDeg_bp b.m)
  · exact ⟨g, hg, h, (ts_nonDeg_iff g hg).1 (h ▸ hb.1)⟩

lemma bead_tgt (b : NB (RC.{u} n) q) (hb : b.Normal) : b.tgt = r1 n := by
  obtain ⟨g, hg, h, -⟩ := bead_ts b hb
  change vtx _ b.τ _ = _
  rw [h]
  exact vtx_ts_tip _ _ _ hg

lemma bead_src_ne (b : NB (RC.{u} n) q) (hb : b.Normal) : b.src ≠ r1 n := by
  obtain ⟨g, hg, h, hinj⟩ := bead_ts b hb
  change vtx _ b.τ _ ≠ _
  rw [h]
  have h0 : g.toOrderHom 0 ≠ Fin.last (n + 1) := by
    intro e
    have := hinj (e.trans hg.symm)
    exact absurd (congrArg Fin.val this) (by simp)
  rw [vtx_ts_base _ _ _ h0]
  exact r0_ne_r1

lemma nword_single (w : NWord (K := RC.{u} n) q (r0 n) (r1 n)) :
    ∃ b, w.1 = [b] ∧ b.Normal ∧ b.src = r0 n := by
  obtain ⟨l, hn, hc⟩ := w
  match l, hn, hc with
  | [], _, hc => exact absurd hc r0_ne_r1
  | [b], hn, hc => exact ⟨b, rfl, hn b List.mem_cons_self, hc.1⟩
  | b :: b' :: l, hn, hc =>
    exfalso
    have h1 : b'.src = b.tgt := hc.2.1
    rw [bead_tgt b (hn b List.mem_cons_self)] at h1
    exact bead_src_ne b' (hn b' (List.mem_cons_of_mem _ List.mem_cons_self)) h1

section FlagOf

/-- A non-tip vertex of `[n + 1]`, read in `[n]`. -/
def lft (y : Fin (n + 2)) (hy : y ≠ Fin.last _) : Lb.{u} n := ULift.up (y.castPred hy)

lemma cs_lft (y : Fin (n + 2)) (hy : y ≠ Fin.last _) : cs (lft.{u} y hy) = y :=
  Fin.castSucc_castPred y hy

variable {m : ℕ} (g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) (hg : g.toOrderHom (Fin.last _) = Fin.last (n + 1))
  (F : Fl (m + 1) q) (hinj : Function.Injective g.toOrderHom) (h0 : g.toOrderHom 0 ≠ Fin.last _)
  (hbot : F.bot = {0, Fin.last (m + 1)}) (htop : F.top = Finset.univ)

/-- **The positive normal flag of a bead.** -/
noncomputable def flB : Flag (Lb.{u} n) q where
  B t := exB (⟨m, ts g hg, F⟩ : NB (RC.{u} n) q) t
  mono s t hst x hx := by
    rw [mem_exB_ts] at hx ⊢
    obtain ⟨s', hs', e⟩ := hx
    exact ⟨s', F.mono hst hs', e⟩
  r := lft _ h0
  B0 := by
    ext x
    rw [mem_exB_ts, Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs, e⟩
      change s ∈ F.bot at hs
      rw [hbot, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact cs_injective (e.symm.trans (cs_lft.{u} _ h0).symm)
      · exact absurd (hg.symm.trans e) (fun h => cs_ne_last x h.symm)
    · rintro rfl
      exact ⟨0, by change (0 : Fin (m + 2)) ∈ F.bot; rw [hbot]; simp, (cs_lft.{u} _ h0).symm⟩
  ge t x hx := by
    rw [mem_exB_ts] at hx
    obtain ⟨s, -, e⟩ := hx
    rw [← cs_le_cs, cs_lft, ← e]
    exact g.toOrderHom.monotone (Fin.zero_le s)

include htop in
lemma mem_Vt_flB (y : Fin (n + 2)) :
    y ∈ Vt (flB.{u} g hg F h0 hbot) (Fin.last q) ↔ ∃ s, g.toOrderHom s = y := by
  rw [mem_Vt]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨_, hg⟩
    · obtain ⟨s, -, e⟩ := (mem_exB_ts _ _ _ _ _).1 hx
      exact ⟨s, e⟩
  · rintro ⟨s, rfl⟩
    by_cases hs : g.toOrderHom s = Fin.last _
    · exact Or.inl hs
    · refine Or.inr ⟨lft _ hs, (mem_exB_ts _ _ _ _ _).2 ⟨s, ?_, cs_lft.{u} _ hs⟩, cs_lft.{u} _ hs⟩
      change s ∈ F.top
      rw [htop]; exact Finset.mem_univ _

include htop hinj in
lemma card_flB : ((flB.{u} g hg F h0 hbot).B (Fin.last q)).card = m + 1 := by
  classical
  have e : Vt (flB.{u} g hg F h0 hbot) (Fin.last q) = Finset.univ.image g.toOrderHom := by
    ext y
    rw [mem_Vt_flB g hg F h0 hbot htop, Finset.mem_image]
    simp
  have := card_Vt (flB.{u} g hg F h0 hbot) (Fin.last q)
  rw [e, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  simp only [SimplexCategory.len_mk] at this
  omega

include htop in
/-- **A normal bead is the bead of its flag.** -/
lemma bead_eq_beadD :
    (⟨m, ts g hg, F⟩ : NB (RC.{u} n) q) =
      beadD (flB.{u} g hg F h0 hbot) m (card_flB g hg F hinj h0 hbot htop) := by
  have : Mono g := SimplexCategory.mono_iff_injective.2 hinj
  have hgg : g = gB (flB.{u} g hg F h0 hbot) m (card_flB g hg F hinj h0 hbot htop) :=
    emb_unique _ _ _ g fun s => (mem_Vt_flB g hg F h0 hbot htop _).2 ⟨s, rfl⟩
  have hF : F = flD (flB.{u} g hg F h0 hbot) m (card_flB g hg F hinj h0 hbot htop) := by
    refine Fl.ext' (funext fun t => Finset.ext fun s => ?_)
    rw [mem_flD, ← hgg, mem_Vt]
    constructor
    · intro hs
      by_cases e : g.toOrderHom s = Fin.last _
      · exact Or.inl e
      · exact Or.inr ⟨lft _ e, (mem_exB_ts _ _ _ _ _).2 ⟨s, hs, cs_lft.{u} _ e⟩, cs_lft.{u} _ e⟩
    · rintro (e | ⟨x, hx, e⟩)
      · rw [hinj (e.trans hg.symm)]
        exact F.last_mem t
      · obtain ⟨s', hs', e'⟩ := (mem_exB_ts _ _ _ _ _).1 hx
        rwa [hinj (e'.trans e)] at hs'
  change _ = (⟨m, ts (gB _ m _) _, flD _ m _⟩ : NB (RC.{u} n) q)
  rw [ts_eq hgg hg (gB_last _ _ _)]
  exact congrArg _ hF

end FlagOf

/-- **Every normal word from the base point to the tip is the word of a positive flag.** -/
theorem nword_eq (w : NWord (K := RC.{u} n) q (r0 n) (r1 n)) :
    ∃ B : Flag (Lb.{u} n) q, w = wD B (mB B) (hmB B) := by
  obtain ⟨b, hl, hb, hsrc⟩ := nword_single w
  obtain ⟨m, τ, F⟩ := b
  rcases cases_simplex τ with rfl | ⟨g, hg, rfl⟩
  · exact absurd hb.1 (not_nonDeg_bp m)
  have hinj := (ts_nonDeg_iff g hg).1 hb.1
  have hbot : F.bot = {0, Fin.last (m + 1)} := hb.2.1
  have htop : F.top = Finset.univ := hb.2.2
  have h0 : g.toOrderHom 0 ≠ Fin.last _ := by
    intro e
    exact r0_ne_r1 (hsrc.symm.trans (vtx_ts_tip _ _ _ e))
  refine ⟨flB g hg F h0 hbot, ?_⟩
  rw [wD_congr _ (show mB (flB g hg F h0 hbot) = m by
    unfold mB; rw [card_flB g hg F hinj h0 hbot htop]; rfl) _ (card_flB g hg F hinj h0 hbot htop)]
  apply Subtype.ext
  rw [hl, bead_eq_beadD g hg F hinj h0 hbot htop]
  rfl

end StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone
