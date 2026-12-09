module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.NormalizationSurjective
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Reduction
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ChainDeterminedByWord

@[expose] public section

/-!
# The signed-word hammock diagram is proper

The word diagram `s ↦ A_s(C, W; x, y)` is a
proper `Π` diagram (`SignedWordHammockDiagram.SignedWord.IsProper`).

* `col_map_inj`, `col_map_notin`: along an injective word map `α`, the column of `α_* c` at
  `α i` is the column of `c` at `i`, and the columns outside the image of `α` are identities;
* **`mem_range_iff`**: a chain lies in the image of `A(α)` (for injective `α`) iff all its
  columns outside the image of `α` are identities (the preimage is the transpose of the word of
  the selected columns, the omitted identity columns being deleted);
* `map_injective`: `A(α)` is injective in every degree; **`isProper_A`**.
-/

open CategoryTheory Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordProper

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColim StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordRep
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordReduce

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative] {x y : C}
  {p : ℕ}

/-! ### Vertex maps of injective word maps -/

section Vmap

variable {a b : SWordCat} (α : a ⟶ b) (hα : Function.Injective α.f)

include hα in
lemma lt_iff_of_inj (i i' : Fin a.n) : (α.f i).val < (α.f i').val ↔ i.val < i'.val := by
  constructor
  · intro h
    by_contra h'
    have := α.mono (show i' ≤ i from not_lt.1 h')
    exact absurd (lt_of_lt_of_le h this) (lt_irrefl _)
  · intro h
    have h1 := α.mono (show i ≤ i' from h.le)
    have h2 : α.f i ≠ α.f i' := fun e => absurd (hα e) (ne_of_lt (Fin.lt_def.2 h))
    exact lt_of_le_of_ne h1 (fun e => h2 (Fin.ext e))

include hα in
lemma vmap_cs (i : Fin a.n) : (vmap α (α.f i).castSucc).val = i.val := by
  have := vmap_ext (x := vmap α (α.f i).castSucc) (y := ⟨i.val, by omega⟩) fun r => by
    rw [lt_vmap_iff]
    exact (lt_iff_of_inj α hα r i)
  exact congrArg Fin.val this

include hα in
lemma vmap_su (i : Fin a.n) : (vmap α (α.f i).succ).val = i.val + 1 := by
  have := vmap_ext (x := vmap α (α.f i).succ) (y := ⟨i.val + 1, by omega⟩) fun r => by
    rw [lt_vmap_iff]
    change (α.f r).val < (α.f i).val + 1 ↔ r.val < i.val + 1
    have := lt_iff_of_inj α hα i r
    have h2 : α.f r = α.f i ↔ r = i := ⟨fun e => hα e, fun e => e ▸ rfl⟩
    constructor
    · intro h
      by_contra h'
      have : i.val < r.val := by omega
      have := (lt_iff_of_inj α hα i r).2 this
      omega
    · intro h
      rcases Nat.lt_or_ge r.val i.val with h' | h'
      · have := (lt_iff_of_inj α hα r i).2 h'; omega
      · have : r = i := Fin.ext (by omega)
        subst this; omega
  exact congrArg Fin.val this

lemma vmap_notin (j : Fin b.n) (hj : j ∉ Set.range α.f) :
    vmap α j.castSucc = vmap α j.succ :=
  vmap_ext fun r => by
    rw [lt_vmap_iff, lt_vmap_iff]
    change (α.f r).val < j.val ↔ (α.f r).val < j.val + 1
    have : α.f r ≠ j := fun e => hj ⟨r, e⟩
    have : (α.f r).val ≠ j.val := fun e => this (Fin.ext e)
    omega

end Vmap

/-! ### Columns along injective word maps -/

section Cols

variable {a b : SWordCat} (α : a ⟶ b) (hα : Function.Injective α.f)
  (c : Fin (p + 1) ⥤ Ham W a x y)

lemma chain_map (j : Fin (b.n + 1)) :
    chain (c ⋙ wordMap W α x y) (toV j) = chain c (toV (vmap α j)) := rfl

include hα in
lemma col_map_inj (i : Fin a.n) : HEq (col (c ⋙ wordMap W α x y) (α.f i)) (col c i) := by
  have hcs : chain (c ⋙ wordMap W α x y) (toV (α.f i).castSucc) = chain c (toV i.castSucc) :=
    congrArg (fun j => chain c (toV j)) (Fin.ext (vmap_cs α hα i))
  have hsu : chain (c ⋙ wordMap W α x y) (toV (α.f i).succ) = chain c (toV i.succ) :=
    congrArg (fun j => chain c (toV j)) (Fin.ext (vmap_su α hα i))
  have hsg : b.s (α.f i) = a.s i := α.sign i
  by_cases hs : a.s i = true
  · rw [col_fwd _ _ (hsg.trans hs), col_fwd c _ hs]
    refine col_fwd_heq2 hcs hsu _ _ fun k => ?_
    change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map
      (fwdGen b (α.f i) (hsg.trans hs)).toPath) ((Paths.lift (c.obj k).G).map (fwdGen a i hs).toPath)
    erw [Paths.lift_toPath, wordMap_G_map]
    exact lift_heq (Fin.ext (vmap_cs α hα i)) (Fin.ext (vmap_su α hα i)) _ _ _
  · have hs' : a.s i = false := by simpa using hs
    rw [col_bwd _ _ (hsg.trans hs'), col_bwd c _ hs']
    refine col_bwd_heq2 hcs hsu _ _ _ _ fun k => ?_
    change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map
      (bwdGen b (α.f i) (hsg.trans hs')).toPath)
        ((Paths.lift (c.obj k).G).map (bwdGen a i hs').toPath)
    erw [Paths.lift_toPath, wordMap_G_map]
    exact lift_heq (Fin.ext (vmap_su α hα i)) (Fin.ext (vmap_cs α hα i)) _ _ _

lemma col_map_notin (j : Fin b.n) (hj : j ∉ Set.range α.f) :
    Column.IsId (col (c ⋙ wordMap W α x y) j) := by
  have hvm := vmap_notin α j hj
  have hVV : chain (c ⋙ wordMap W α x y) (toV j.castSucc) =
      chain (c ⋙ wordMap W α x y) (toV j.succ) :=
    congrArg (fun j => chain c (toV j)) hvm
  by_cases hs : b.s j = true
  · rw [col_fwd _ _ hs]
    refine isId_fwd_of hVV _ fun k => ?_
    change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map (fwdGen b j hs).toPath) _
    erw [Paths.lift_toPath, wordMap_G_map]
    exact (lift_heq rfl (congrArg toV hvm.symm) _ Path.nil _).trans
      (heq_of_eq (Paths.lift_nil _ _))
  · have hs' : b.s j = false := by simpa using hs
    rw [col_bwd _ _ hs']
    refine isId_bwd_of hVV _ _ fun k => ?_
    change HEq ((Paths.lift ((wordMap W α x y).obj (c.obj k)).G).map (bwdGen b j hs').toPath) _
    erw [Paths.lift_toPath, wordMap_G_map]
    exact (lift_heq (congrArg toV hvm.symm) rfl _ Path.nil _).trans
      (heq_of_eq (Paths.lift_nil _ _))

include hα in
/-- **`A(α)` is injective for an injective word map `α`.** -/
theorem map_injective : Function.Injective
    (fun c : Fin (p + 1) ⥤ Ham W a x y => c ⋙ wordMap W α x y) := by
  intro c d h
  simp only at h
  have hv : ∀ i : Vtx a, chain c i = chain d i := by
    intro i
    obtain ⟨i, hi⟩ := i
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have := congrArg (fun e => chain e (toV (0 : Fin (b.n + 1)))) h
      simp only [chain_map, vmap_zero] at this
      exact (congrArg (fun j => chain c (toV j)) (Fin.ext (Nat.zero_mod _).symm)).trans
        (this.trans (congrArg (fun j => chain d (toV j)) (Fin.ext (Nat.zero_mod _))))
    · have := congrArg (fun e => chain e (toV (α.f ⟨i - 1, by omega⟩).succ)) h
      simp only [chain_map] at this
      have e : vmap α (α.f ⟨i - 1, by omega⟩).succ = ⟨i, hi⟩ :=
        Fin.ext ((vmap_su α hα _).trans (by simp; omega))
      rw [e] at this
      exact this
  refine chain_ext hv fun q => ?_
  have h1 := col_map_inj α hα c q
  have h2 := col_map_inj α hα d q
  rw [h] at h1
  exact h1.symm.trans h2

end Cols

/-! ### The image of an injective word map -/

section Range

variable {b : SWordCat} (c : Fin (p + 1) ⥤ Ham W b x y)

lemma vtx_eq_of_ids (a₀ : ℕ) : ∀ (d : ℕ) (h : a₀ + d ≤ b.n),
    (∀ r (hr : r < b.n), a₀ ≤ r → r < a₀ + d → Column.IsId (col c ⟨r, hr⟩)) →
      vtx c a₀ (by omega) = vtx c (a₀ + d) h
  | 0, _, _ => rfl
  | d + 1, h, hid => (vtx_eq_of_ids a₀ d (by omega) fun r hr h1 h2 => hid r hr h1 (by omega)).trans
      (isId_eq (hid (a₀ + d) (by omega) (by omega) (by omega)))

lemma vtx_eq_of_ids' {i j : ℕ} (hij : i ≤ j) (hj : j ≤ b.n)
    (hid : ∀ r (hr : r < b.n), i ≤ r → r < j → Column.IsId (col c ⟨r, hr⟩)) :
    vtx c i (by omega) = vtx c j hj := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  exact vtx_eq_of_ids c i d hj hid

variable {a : SWordCat} (α : a ⟶ b) (hα : Function.Injective α.f)
  (hid : ∀ j, j ∉ Set.range α.f → Column.IsId (col c j))

/-- The vertex of `t` used for the vertex `i` of `s`: just after the image of position `i - 1`. -/
def vt (i : ℕ) : ℕ := if h : 0 < i ∧ i ≤ a.n then (α.f ⟨i - 1, by omega⟩).val + 1 else 0

lemma vt_le (i : ℕ) : vt α i ≤ b.n := by
  unfold vt; split_ifs with h
  · have := (α.f ⟨i - 1, by omega⟩).isLt; omega
  · omega

lemma notin_of_between (i : ℕ) (hi : i ≤ a.n) (r : ℕ) (hr : r < b.n) (h1 : vt α i ≤ r)
    (h2 : ∀ (hi' : i < a.n), r < (α.f ⟨i, hi'⟩).val) : (⟨r, hr⟩ : Fin b.n) ∉ Set.range α.f := by
  rintro ⟨m, hm⟩
  have hmr : (α.f m).val = r := congrArg Fin.val hm
  rcases Nat.lt_or_ge m.val i with hmi | hmi
  · -- `m ≤ i - 1`, so `α m ≤ α (i - 1) < vt i ≤ r`
    have hi0 : 0 < i := by omega
    have : vt α i = (α.f ⟨i - 1, by omega⟩).val + 1 := by unfold vt; rw [dite_eq_left ⟨hi0, hi⟩]
    have hle := α.mono (show m ≤ ⟨i - 1, by omega⟩ from Fin.mk_le_mk.2 (by omega))
    have : (α.f m).val ≤ (α.f ⟨i - 1, by omega⟩).val := hle
    omega
  · have hia : i < a.n := lt_of_le_of_lt hmi m.isLt
    have hle := α.mono (show (⟨i, hia⟩ : Fin a.n) ≤ m from Fin.mk_le_mk.2 hmi)
    have : (α.f ⟨i, hia⟩).val ≤ (α.f m).val := hle
    have := h2 hia
    omega

include hα hid in
lemma src_eq (i : ℕ) (hi : i < a.n) :
    vtx c (vt α i) (vt_le α i) = vtx c (α.f ⟨i, hi⟩).val (by have := (α.f ⟨i, hi⟩).isLt; omega) := by
  refine vtx_eq_of_ids' c ?_ _ fun r hr h1 h2 => hid _ (notin_of_between α i hi.le r hr h1
    fun _ => h2)
  unfold vt; split_ifs with h
  · have := (lt_iff_of_inj α hα ⟨i - 1, by omega⟩ ⟨i, hi⟩).2 (by simp; omega); omega
  · omega

include hid in
lemma last_eq : vtx c (vt α a.n) (vt_le α a.n) = vtx c b.n le_rfl :=
  vtx_eq_of_ids' c (vt_le α a.n) le_rfl fun r hr h1 _ => hid _ (notin_of_between α a.n le_rfl r
    hr h1 fun h => absurd h (lt_irrefl _))

/-- The presented word of the columns of `c` at the image of `α`. -/
noncomputable def selNW : NW (VChain.const (W := W) p x) (VChain.const p y) := by
  classical
  exact
    { n := a.n
      V := fun i => if h : i ≤ a.n then vtx c (vt α i) (vt_le α i) else VChain.const p y
      E := fun i hi =>
        Quiver.Hom.cast
          ((dite_eq_left hi.le).trans (src_eq c α hα hid i hi)).symm
          ((dite_eq_left (show i + 1 ≤ a.n by omega)).trans (vtx_congr c (by
            unfold vt; rw [dite_eq_left ⟨by omega, by omega⟩]; rfl) (vt_le α (i + 1))
              (α.f ⟨i, hi⟩).isLt)).symm
          (col c (α.f ⟨i, hi⟩) : vtx c (α.f ⟨i, hi⟩).val (by omega) ⟶
            vtx c ((α.f ⟨i, hi⟩).val + 1) (α.f ⟨i, hi⟩).isLt)
      h0 := (dite_eq_left (Nat.zero_le _)).trans ((vtx_congr c (by unfold vt; simp) _ _).trans
        (vtx_zero c))
      hn := (dite_eq_left le_rfl).trans ((last_eq c α hid).trans
        ((vtx_congr c (Nat.zero_add _).symm _ _).trans (vtx_last c))) }


lemma selNW_n : (selNW c α hα hid).n = a.n := rfl

lemma selNW_V (i : ℕ) (hi : i ≤ a.n) :
    (selNW c α hα hid).V i = vtx c (vt α i) (vt_le α i) := by
  unfold selNW; exact dite_eq_left hi

lemma selNW_E (i : ℕ) (hi : i < a.n) :
    HEq ((selNW c α hα hid).E i hi) (col c (α.f ⟨i, hi⟩)) := by
  unfold selNW; exact Quiver.Hom.cast_heq _ _ _

lemma sword_eq {a a' : SWord} (hn : a.n = a'.n) (hs : ∀ q : Fin a.n, a.s q = a'.s (Fin.cast hn q)) :
    a = a' := by
  obtain ⟨n, f⟩ := a
  obtain ⟨n', f'⟩ := a'
  simp only at hn
  subst hn
  have : f = f' := funext fun q => hs q
  subst this; rfl

lemma isFwd_selNW_E (q : Fin a.n) : ((selNW c α hα hid).E q.val q.isLt).IsFwd = a.s q := by
  have hF : (selNW c α hα hid).V q.val = chain c (toV (α.f q).castSucc) :=
    (selNW_V c α hα hid q.val q.isLt.le).trans (src_eq c α hα hid q.val q.isLt)
  have hG : (selNW c α hα hid).V (q.val + 1) = chain c (toV (α.f q).succ) :=
    (selNW_V c α hα hid (q.val + 1) q.isLt).trans (vtx_congr c (by
      unfold vt; rw [dite_eq_left ⟨by omega, q.isLt⟩]; rfl) _ (α.f q).isLt)
  have := isFwd_heq hF hG _ _ (selNW_E c α hα hid q.val q.isLt)
  rw [this, isFwd_col]
  exact α.sign q

lemma sw_selNW : sw (selNW c α hα hid) = a :=
  sword_eq rfl fun q => isFwd_selNW_E c α hα hid q

/-- The injective word map out of the sign word of the selected columns. -/
def αsel : (sw (selNW c α hα hid) : SWordCat) ⟶ b where
  f := α.f
  mono := α.mono
  sign q := (α.sign q).trans (isFwd_selNW_E c α hα hid q).symm

include hα hid in
lemma chain_sel (j : Fin (b.n + 1)) :
    chain (tr (selNW c α hα hid) ⋙ wordMap W (αsel c α hα hid) x y) (toV j) = chain c (toV j) := by
  have hj := j.isLt
  set m := (vmap (αsel c α hα hid) j).val with hm
  have hma : m ≤ a.n := Nat.lt_succ_iff.mp (vmap (αsel c α hα hid) j).isLt
  change (selNW c α hα hid).V m = vtx c j.val (by omega)
  rw [selNW_V c α hα hid m hma]
  have hlt : ∀ r : Fin a.n, r.val < m ↔ (α.f r).val < j.val := fun r =>
    (lt_vmap_iff (αsel c α hα hid) j r)
  have hvt : vt α m ≤ j.val := by
    unfold vt; split_ifs with h
    · have := (hlt ⟨m - 1, by omega⟩).1 (by simp; omega); omega
    · omega
  refine vtx_eq_of_ids' c hvt (by omega) fun r hr h1 h2 => hid _ ?_
  refine notin_of_between α m hma r hr h1 fun hm' => ?_
  have := (hlt ⟨m, hm'⟩).not.1 (lt_irrefl _)
  omega

include hα hid in
/-- `c` is the image of the transpose of its selected columns. -/
theorem sel_eq : tr (selNW c α hα hid) ⋙ wordMap W (αsel c α hα hid) x y = c := by
  have hα' : Function.Injective (αsel c α hα hid).f := hα
  refine chain_ext (fun i => chain_sel c α hα hid i) fun j => ?_
  by_cases hj : j ∈ Set.range α.f
  · obtain ⟨i, rfl⟩ := hj
    refine (col_map_inj (αsel c α hα hid) hα' (tr (selNW c α hα hid)) i).trans ?_
    refine (heq_of_eq (col_tr (selNW c α hα hid) i)).trans ?_
    exact selNW_E c α hα hid i.val i.isLt
  · refine isId_heq (chain_sel c α hα hid _) (chain_sel c α hα hid _) _ _
      (col_map_notin (αsel c α hα hid) _ j hj) (hid j hj) ?_
    rw [isFwd_col, isFwd_col]

end Range

lemma exists_transport {a a' b : SWordCat} (h : a = a') (α : a ⟶ b) (α' : a' ⟶ b)
    (hf : ∀ i : Fin a.n, (α.f i).val = (α'.f (Fin.cast (congrArg SWord.n h) i)).val)
    (c : Fin (p + 1) ⥤ Ham W b x y) :
    (∃ c', c' ⋙ wordMap W α' x y = c) → ∃ c', c' ⋙ wordMap W α x y = c := by
  subst h
  have : α = α' := SWord.Hom.ext (funext fun i => Fin.ext (hf i))
  subst this; exact id

/-- **The image of an injective word map**: a chain lies in the image of `A(α)` iff all its columns
outside the image of `α` are identities. -/
theorem mem_range_iff {a b : SWordCat} (α : a ⟶ b) (hα : Function.Injective α.f)
    (c : Fin (p + 1) ⥤ Ham W b x y) :
    (∃ c', c' ⋙ wordMap W α x y = c) ↔ ∀ j, j ∉ Set.range α.f → Column.IsId (col c j) := by
  constructor
  · rintro ⟨c', rfl⟩ j hj
    exact col_map_notin α c' j hj
  · intro hid
    exact exists_transport (sw_selNW c α hα hid).symm α (αsel c α hα hid) (fun _ => rfl) c
      ⟨_, sel_eq c α hα hid⟩

/-- The word diagram
`s ↦ A_s(C, W; x, y)` is a proper `Π` diagram. -/
theorem isProper_A : IsProper (A W x y) := by
  constructor
  · intro a b α hα
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [CategoryTheory.mono_iff_injective]
    exact map_injective α hα (p := n.unop.len)
  · intro a₁ a₂ b α₁ α₂ hα₁ hα₂ n
    set S := Finset.univ.image α₁.f ∩ Finset.univ.image α₂.f
    have hS : Set.range (subwordIncl b S).f = (S : Set (Fin b.n)) := range_subwordIncl b S
    have hinj := subwordIncl_injective b S
    refine Set.ext fun (c : Fin (n.unop.len + 1) ⥤ Ham W b x y) => ?_
    change (∃ c₁, c₁ ⋙ wordMap W α₁ x y = c) ∧ (∃ c₂, c₂ ⋙ wordMap W α₂ x y = c) ↔
      ∃ c₀, c₀ ⋙ wordMap W (subwordIncl b S) x y = c
    rw [mem_range_iff α₁ hα₁, mem_range_iff α₂ hα₂, mem_range_iff _ hinj, hS]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      simp only [Finset.coe_inter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_inter_iff, not_and_or, S] at hj
      rcases hj with hj | hj
      · exact h1 j hj
      · exact h2 j hj
    · intro h
      refine ⟨fun j hj => h j ?_, fun j hj => h j ?_⟩
      · simp only [Finset.coe_inter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_inter_iff, S]
        exact fun hh => hj hh.1
      · simp only [Finset.coe_inter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_inter_iff, S]
        exact fun hh => hj hh.2

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordProper
