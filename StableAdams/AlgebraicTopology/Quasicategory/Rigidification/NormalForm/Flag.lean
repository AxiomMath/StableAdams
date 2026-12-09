module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Presentation
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Flags in the retained thickening `T[n]`

A `q`-simplex of `T[n](a, b)` (the nerve of the inclusion-ordered endpoint paths from `a` to `b`)
is a monotone chain `U₀ ⊆ ⋯ ⊆ U_q` of subsets of `[a, b]` containing `a` and `b` (`sv`, `chain_ext`).
`Fl n q` is the type of such chains from `0` to `n`, with pullback along ordinal maps whose
endpoints land in `U₀` (`Fl.pull`) and pushforward along endpoint-preserving ordinal maps
(`Fl.push`); `ofFl F` is the `q`-simplex of `T[n](0, n)` of `F`.

Also: the interval maps `ivl a d : ⦋d⦌ ⟶ ⦋n⦌` (`t ↦ a + t`), the order embedding `embU U` of a
finset, and the elementary facts on epis and monos of `SimplexCategory` used by the normal form.
-/

open CategoryTheory Simplicial Opposite SimplicialThickening

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

universe u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

/-! ### Objects and chains of `T[n]` -/

/-- The object `i` of `T[n]`. -/
abbrev tO (n : ℕ) (i : Fin (n + 1)) : T.{u} n := SimplicialThickening.mk (ULift.up i)

/-- A `q`-simplex of `T[n](a, b)`, read as a composable chain of paths. -/
abbrev chainCA {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) :
    ComposableArrows (a ⟶ b) q := p

/-- The vertex set `U_i ⊆ Fin (n + 1)` of a chain at the index `i`. -/
noncomputable def sv {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (i : Fin (q + 1)) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun t => ULift.up t ∈ ((chainCA p).obj i).I

lemma mem_sv {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (i : Fin (q + 1))
    (t : Fin (n + 1)) : t ∈ sv p i ↔ ULift.up t ∈ ((chainCA p).obj i).I := by
  classical
  unfold sv
  simp

lemma sv_mono {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) : Monotone (sv p) := by
  intro i j hij t ht
  rw [mem_sv] at ht ⊢
  exact ((chainCA p).map (homOfLE hij)).hom.1.1 ht

lemma a_mem_sv {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (i : Fin (q + 1)) :
    a.as.down ∈ sv p i := by
  rw [mem_sv]; exact ((chainCA p).obj i).left

lemma b_mem_sv {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (i : Fin (q + 1)) :
    b.as.down ∈ sv p i := by
  rw [mem_sv]; exact ((chainCA p).obj i).right

lemma le_of_mem_sv {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) {i : Fin (q + 1)}
    {t : Fin (n + 1)} (ht : t ∈ sv p i) : a.as.down ≤ t ∧ t ≤ b.as.down := by
  rw [mem_sv] at ht
  exact ⟨((chainCA p).obj i).left_le _ ht, ((chainCA p).obj i).le_right _ ht⟩

lemma ab_le {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) : a.as.down ≤ b.as.down :=
  (le_of_mem_sv p (b_mem_sv p 0)).1

/-- **Chains are determined by their vertex sets.** -/
lemma chain_ext {n q : ℕ} {a b : T.{u} n}
    {p p' : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)}
    (h : ∀ i, sv p i = sv p' i) : p = p' := by
  change chainCA p = chainCA p'
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j f => ?_)
  · apply SimplicialThickening.Path.ext
    ext ⟨t⟩
    have := h i
    rw [Finset.ext_iff] at this
    simpa [mem_sv] using this t
  · apply InducedCategory.hom_ext
    apply Subsingleton.elim

lemma sv_lid {n q : ℕ} (a : T.{u} n) (i : Fin (q + 1)) : sv (lid q a) i = {a.as.down} := by
  ext t
  rw [mem_sv, Finset.mem_singleton]
  change ULift.up t ∈ ({a.as} : Set _) ↔ _
  rw [Set.mem_singleton_iff]
  exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩

lemma sv_lcomp {n q : ℕ} {a b c : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (p' : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋q⦌)) (i : Fin (q + 1)) :
    sv (lcomp q p p') i = sv p i ∪ sv p' i := by
  ext t
  rw [Finset.mem_union, mem_sv, mem_sv, mem_sv]
  rfl

/-- The thickened ordinal map acts on vertex sets by direct image. -/
lemma sv_tf {n n' q : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (i : Fin (q + 1)) :
    sv (((tf θ).map a b).app _ p) i = (sv p i).image θ.toOrderHom := by
  ext t
  rw [mem_sv, Finset.mem_image]
  change ULift.up t ∈ (θ.toOrderHom.uliftMap '' ((chainCA p).obj i).I) ↔ _
  constructor
  · rintro ⟨⟨s⟩, hs, hst⟩
    exact ⟨s, (mem_sv p i s).2 hs, congrArg ULift.down hst⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s⟩, (mem_sv p i s).1 hs, rfl⟩

/-! ### Flags from `0` to `n` -/

/-- **A degree-`q` flag on `[n]` from `0` to `n`**: a monotone chain of vertex sets with `0` and
`n` in the first (hence every) set. -/
structure Fl (n q : ℕ) where
  /-- the sets `U_i` -/
  S : Fin (q + 1) → Finset (Fin (n + 1))
  mono : Monotone S
  h0 : (0 : Fin (n + 1)) ∈ S 0
  hl : Fin.last n ∈ S 0

namespace Fl

variable {n q : ℕ}

@[ext]
lemma ext' {F G : Fl n q} (h : F.S = G.S) : F = G := by
  cases F; cases G; cases h; rfl

lemma zero_mem (F : Fl n q) (i : Fin (q + 1)) : (0 : Fin (n + 1)) ∈ F.S i :=
  F.mono (Fin.zero_le i) F.h0

lemma last_mem (F : Fl n q) (i : Fin (q + 1)) : Fin.last n ∈ F.S i :=
  F.mono (Fin.zero_le i) F.hl

/-- The top set `U_q`. -/
abbrev top (F : Fl n q) : Finset (Fin (n + 1)) := F.S (Fin.last q)

/-- The joint set `U_0`. -/
abbrev bot (F : Fl n q) : Finset (Fin (n + 1)) := F.S 0

lemma bot_le_top (F : Fl n q) : F.bot ⊆ F.top := F.mono (Fin.zero_le _)

lemma S_le_top (F : Fl n q) (i : Fin (q + 1)) : F.S i ⊆ F.top := F.mono (Fin.le_last _)

/-- **Pullback** of a monotone chain along an ordinal map whose endpoints lie in `U₀`. -/
noncomputable def pullR {r : ℕ} (e : ⦋r⦌ ⟶ ⦋n⦌) (S : Fin (q + 1) → Finset (Fin (n + 1)))
    (hS : Monotone S) (h0 : e.toOrderHom 0 ∈ S 0) (hl : e.toOrderHom (Fin.last r) ∈ S 0) :
    Fl r q := by
  classical
  exact
  { S := fun i => Finset.univ.filter fun t => e.toOrderHom t ∈ S i
    mono := fun i j hij t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hS hij ht
    h0 := by simpa using h0
    hl := by simpa using hl }

lemma mem_pullR {r : ℕ} (e : ⦋r⦌ ⟶ ⦋n⦌) (S : Fin (q + 1) → Finset (Fin (n + 1)))
    (hS : Monotone S) (h0 : e.toOrderHom 0 ∈ S 0) (hl : e.toOrderHom (Fin.last r) ∈ S 0)
    (i : Fin (q + 1)) (t : Fin (r + 1)) :
    t ∈ (pullR e S hS h0 hl).S i ↔ e.toOrderHom t ∈ S i := by
  classical
  unfold pullR
  simp

/-- Pullback of a flag. -/
noncomputable def pull {r : ℕ} (F : Fl n q) (e : ⦋r⦌ ⟶ ⦋n⦌) (h0 : e.toOrderHom 0 ∈ F.S 0)
    (hl : e.toOrderHom (Fin.last r) ∈ F.S 0) : Fl r q :=
  pullR e F.S F.mono h0 hl

lemma mem_pull {r : ℕ} (F : Fl n q) (e : ⦋r⦌ ⟶ ⦋n⦌) (h0 : e.toOrderHom 0 ∈ F.S 0)
    (hl : e.toOrderHom (Fin.last r) ∈ F.S 0) (i : Fin (q + 1)) (t : Fin (r + 1)) :
    t ∈ (F.pull e h0 hl).S i ↔ e.toOrderHom t ∈ F.S i :=
  mem_pullR _ _ _ _ _ _ _

/-- **Pushforward** of a flag along an endpoint-preserving ordinal map. -/
noncomputable def push {n' : ℕ} (F : Fl n q) (ψ : ⦋n⦌ ⟶ ⦋n'⦌) (h0 : ψ.toOrderHom 0 = 0)
    (hl : ψ.toOrderHom (Fin.last n) = Fin.last n') : Fl n' q := by
  classical
  exact
  { S := fun i => (F.S i).image ψ.toOrderHom
    mono := fun i j hij => Finset.image_subset_image (F.mono hij)
    h0 := Finset.mem_image.2 ⟨0, F.h0, h0⟩
    hl := Finset.mem_image.2 ⟨_, F.hl, hl⟩ }

lemma push_S {n' : ℕ} (F : Fl n q) (ψ : ⦋n⦌ ⟶ ⦋n'⦌) (h0 : ψ.toOrderHom 0 = 0)
    (hl : ψ.toOrderHom (Fin.last n) = Fin.last n') (i : Fin (q + 1)) :
    (F.push ψ h0 hl).S i = (F.S i).image ψ.toOrderHom := by
  classical
  unfold push
  congr 1

lemma pull_pull {r s : ℕ} (F : Fl n q) (e : ⦋r⦌ ⟶ ⦋n⦌) (g : ⦋s⦌ ⟶ ⦋r⦌)
    (h0 : e.toOrderHom 0 ∈ F.S 0) (hl : e.toOrderHom (Fin.last r) ∈ F.S 0)
    (h0' : g.toOrderHom 0 ∈ (F.pull e h0 hl).S 0) (hl' : g.toOrderHom (Fin.last s) ∈ (F.pull e h0 hl).S 0)
    (h0'' : (g ≫ e).toOrderHom 0 ∈ F.S 0) (hl'' : (g ≫ e).toOrderHom (Fin.last s) ∈ F.S 0) :
    (F.pull e h0 hl).pull g h0' hl' = F.pull (g ≫ e) h0'' hl'' := by
  ext i t
  rw [mem_pull, mem_pull, mem_pull]
  rfl

lemma pull_id (F : Fl n q) (h0 hl) : F.pull (𝟙 _) h0 hl = F := by
  ext i t
  rw [mem_pull]
  rfl

lemma push_id (F : Fl n q) (h0 hl) : F.push (𝟙 _) h0 hl = F := by
  ext i t
  rw [push_S]
  simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, Finset.image_id]

lemma push_push {n' n'' : ℕ} (F : Fl n q) (ψ : ⦋n⦌ ⟶ ⦋n'⦌) (χ : ⦋n'⦌ ⟶ ⦋n''⦌)
    (h0 : ψ.toOrderHom 0 = 0) (hl : ψ.toOrderHom (Fin.last n) = Fin.last n')
    (h0' : χ.toOrderHom 0 = 0) (hl' : χ.toOrderHom (Fin.last n') = Fin.last n'')
    (h0'' : (ψ ≫ χ).toOrderHom 0 = 0) (hl'' : (ψ ≫ χ).toOrderHom (Fin.last n) = Fin.last n'') :
    (F.push ψ h0 hl).push χ h0' hl' = F.push (ψ ≫ χ) h0'' hl'' := by
  ext i t
  rw [push_S, push_S, push_S, Finset.image_image]
  rfl

end Fl

/-- **The `q`-simplex of `T[n](0, n)` of a flag.** -/
def ofFl {n q : ℕ} (F : Fl n q) :
    (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n 0) (tO.{u} n (Fin.last n))).obj (op ⦋q⦌) :=
  (show ComposableArrows ((tO.{u} n 0) ⟶ (tO.{u} n (Fin.last n))) q from
  { obj := fun i =>
      { I := {t | t.down ∈ F.S i}
        left := F.zero_mem i
        right := F.last_mem i
        left_le := fun t _ => Fin.zero_le t.down
        le_right := fun t _ => Fin.le_last t.down }
    map := fun {i j} h => InducedCategory.homMk (homOfLE fun t ht => F.mono (leOfHom h) ht)
    map_id := fun _ => InducedCategory.hom_ext (Subsingleton.elim _ _)
    map_comp := fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _) })

lemma sv_ofFl {n q : ℕ} (F : Fl n q) (i : Fin (q + 1)) : sv (ofFl.{u} F) i = F.S i := by
  ext t
  rw [mem_sv]
  rfl

/-- The flag of a chain from `0` to `n`. -/
noncomputable def toFl {n q : ℕ}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n 0) (tO.{u} n (Fin.last n))).obj (op ⦋q⦌)) :
    Fl n q where
  S := sv p
  mono := sv_mono p
  h0 := a_mem_sv p 0
  hl := b_mem_sv p 0

lemma ofFl_toFl {n q : ℕ}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n 0) (tO.{u} n (Fin.last n))).obj (op ⦋q⦌)) :
    ofFl (toFl p) = p :=
  chain_ext fun i => sv_ofFl _ i

lemma toFl_ofFl {n q : ℕ} (F : Fl n q) : toFl (ofFl.{u} F) = F :=
  Fl.ext' (funext fun i => sv_ofFl.{u} F i)

/-! ### Ordinal maps -/

/-- **The interval map** `⦋d⦌ ⟶ ⦋n⦌`, `t ↦ a + t`. -/
def ivl (a d n : ℕ) (h : a + d ≤ n) : ⦋d⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨fun t => ⟨a + t.val, by omega⟩, fun s t hst => by
      change a + s.val ≤ a + t.val
      have : s.val ≤ t.val := hst
      omega⟩

@[simp]
lemma ivl_val (a d n : ℕ) (h : a + d ≤ n) (t : Fin (d + 1)) :
    ((ivl a d n h).toOrderHom t).val = a + t.val := rfl

instance ivl_mono (a d n : ℕ) (h : a + d ≤ n) : Mono (ivl a d n h) := by
  rw [SimplexCategory.mono_iff_injective]
  intro s t hst
  have := congrArg Fin.val hst
  simp only [ivl_val] at this
  exact Fin.ext (by omega)

/-- The order embedding of a finset of `Fin (n + 1)` as an ordinal map. -/
noncomputable def embU {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U.Nonempty) :
    ⦋U.card - 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨U.orderEmbOfFin (k := U.card - 1 + 1) (by have := hU.card_pos; omega),
      (U.orderEmbOfFin _).monotone⟩

lemma embU_apply {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U.Nonempty) (t : Fin (U.card - 1 + 1)) :
    (embU U hU).toOrderHom t =
      U.orderEmbOfFin (k := U.card - 1 + 1) (by have := hU.card_pos; omega) t := rfl

instance embU_mono {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U.Nonempty) : Mono (embU U hU) := by
  rw [SimplexCategory.mono_iff_injective]
  intro s t hst
  rw [embU_apply, embU_apply] at hst
  exact (U.orderEmbOfFin _).injective hst

lemma embU_mem {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U.Nonempty) (t : Fin (U.card - 1 + 1)) :
    (embU U hU).toOrderHom t ∈ U := by
  rw [embU_apply]; exact Finset.orderEmbOfFin_mem _ _ _

lemma mem_range_embU {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U.Nonempty) {s : Fin (n + 1)}
    (hs : s ∈ U) : ∃ t, (embU U hU).toOrderHom t = s := by
  have := Finset.range_orderEmbOfFin U (k := U.card - 1 + 1) (by have := hU.card_pos; omega)
  have hs' : s ∈ Set.range (U.orderEmbOfFin (k := U.card - 1 + 1) (by have := hU.card_pos; omega)) := by
    rw [this]; exact hs
  obtain ⟨t, ht⟩ := hs'
  exact ⟨t, ht⟩

/-- A strictly monotone map into a finset of the same cardinality is its order embedding. -/
lemma eq_embU {n r : ℕ} (U : Finset (Fin (n + 1))) (hU : U.Nonempty) (hr : r = U.card - 1)
    (e : ⦋r⦌ ⟶ ⦋n⦌) [Mono e] (he : ∀ t, e.toOrderHom t ∈ U) :
    HEq e (embU U hU) := by
  subst hr
  refine heq_of_eq ?_
  ext t : 3
  have hinj : Function.Injective e.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  have hsm : StrictMono e.toOrderHom := e.toOrderHom.monotone.strictMono_of_injective hinj
  have := Finset.orderEmbOfFin_unique (s := U) (k := U.card - 1 + 1)
    (by have := hU.card_pos; omega) he hsm
  exact congrFun this t

/-! ### Epis and monos of `SimplexCategory` -/

lemma epi_zero {n m : ℕ} (s : ⦋n⦌ ⟶ ⦋m⦌) [Epi s] : s.toOrderHom 0 = 0 := by
  obtain ⟨t, ht⟩ := SimplexCategory.epi_iff_surjective.1 (inferInstance : Epi s) 0
  exact le_antisymm (ht ▸ s.toOrderHom.monotone (Fin.zero_le t)) (Fin.zero_le _)

lemma epi_last {n m : ℕ} (s : ⦋n⦌ ⟶ ⦋m⦌) [Epi s] : s.toOrderHom (Fin.last n) = Fin.last m := by
  obtain ⟨t, ht⟩ := SimplexCategory.epi_iff_surjective.1 (inferInstance : Epi s) (Fin.last m)
  exact le_antisymm (Fin.le_last _) (ht ▸ s.toOrderHom.monotone (Fin.le_last t))

lemma surj_of_epi {n m : ℕ} (s : ⦋n⦌ ⟶ ⦋m⦌) [Epi s] : Function.Surjective s.toOrderHom :=
  SimplexCategory.epi_iff_surjective.1 inferInstance

lemma inj_of_mono {n m : ℕ} (s : ⦋n⦌ ⟶ ⦋m⦌) [Mono s] : Function.Injective s.toOrderHom :=
  SimplexCategory.mono_iff_injective.1 inferInstance

/-- Epi–mono factorization in `SimplexCategory` with explicit dimensions. -/
lemma exists_epi_mono {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    ∃ (r : ℕ) (p : ⦋n⦌ ⟶ ⦋r⦌) (i : ⦋r⦌ ⟶ ⦋m⦌), Epi p ∧ Mono i ∧ p ≫ i = f :=
  ⟨(Limits.image f).len, Limits.factorThruImage f, Limits.image.ι f, inferInstance, inferInstance,
    Limits.image.fac f⟩

/-- A mono `⦋r⦌ ⟶ ⦋n⦌` which is surjective is the identity (after `r = n`). -/
lemma mono_surj_eq_id {n r : ℕ} (e : ⦋r⦌ ⟶ ⦋n⦌) [Mono e] (he : Function.Surjective e.toOrderHom) :
    ∃ h : r = n, HEq e (𝟙 ⦋n⦌) := by
  have : Epi e := SimplexCategory.epi_iff_surjective.2 he
  have h1 := SimplexCategory.len_le_of_mono e
  have h2 := SimplexCategory.len_le_of_epi e
  have hrn : r = n := le_antisymm h1 h2
  subst hrn
  exact ⟨rfl, heq_of_eq (SimplexCategory.eq_id_of_mono e)⟩

end StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
