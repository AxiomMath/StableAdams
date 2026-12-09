module

public import StableAdams.Topology.CWComplex.Attachment.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import StableAdams.Topology.Homotopy.Telescope.QuotientTopology

@[expose] public section

/-!
# Sequential colimits of closed attachments

* An abstract compact-smallness lemma: for a space with the weak final topology of an increasing
  sequence of stages whose new points are closed, every compact subset lies in one stage.
* The weak union `Telescope.Union S` of closed inclusions of `T₁` (in particular Hausdorff)
  stages: compact smallness and continuous factorization of maps from compact spaces.
* The ordinary sequential colimit `Colim f` of a sequence `f n : X n → X (n + 1)`, the quotient
  of `Σ n, X n` with the final topology; its universal property for maps and homotopies, the
  closed embedding and HEP of each stage, compact smallness when new points are closed,
  Hausdorffness under an open-extension property, compact generation, weak Hausdorffness and
  well-pointedness.
* Attachment steps `IsAttachStep` (an `inBase` of an `Attach` of relative CW pairs, up to
  homeomorphism) satisfy all hypotheses; disk attachments are attachment steps.
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u v w x y

namespace StableAdams.ArithmeticFractureSquare.CWHEP

/-! ### Abstract compact smallness -/

section Abstract

variable {U : Type*} [TopologicalSpace U] {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
  (ι : ∀ n, X n → U)

/-- **Compact smallness, abstract form.** Let `U` carry the weak final topology of maps
`ι n : X n → U` with increasing ranges covering `U`, and suppose every point outside the zeroth
stage is closed. Then every compact subset of `U` lies in one stage. -/
theorem exists_stage_of_isCompact
    (hfinal : ∀ T : Set U, (∀ n, IsClosed (ι n ⁻¹' T)) → IsClosed T)
    (hcont : ∀ n, Continuous (ι n))
    (hmono : ∀ {m n : ℕ}, m ≤ n → range (ι m) ⊆ range (ι n))
    (hcover : ∀ p, ∃ n, p ∈ range (ι n))
    (hpt : ∀ p, p ∉ range (ι 0) → IsClosed ({p} : Set U))
    {K : Set U} (hK : IsCompact K) : ∃ n, K ⊆ range (ι n) := by
  by_contra hne
  push Not at hne
  choose p hpK hpn using fun n => not_subset.1 (hne n)
  have hcl : ∀ E ⊆ range p, IsClosed E := by
    intro E hE
    refine hfinal E fun j => ?_
    have : ι j ⁻¹' E = ⋃ n ∈ {n | n < j ∧ p n ∈ E}, ι j ⁻¹' {p n} := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop, mem_ofPred_eq]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := hE hz
        refine ⟨n, ⟨?_, hn ▸ hz⟩, hn.symm⟩
        by_contra hjn
        exact hpn n (hmono (not_lt.1 hjn) ⟨z, hn.symm⟩)
      · rintro ⟨n, ⟨-, hn⟩, hz⟩
        rw [hz]; exact hn
    rw [this]
    refine Set.Finite.isClosed_biUnion ((finite_lt_nat j).subset fun n hn => hn.1) fun n _ => ?_
    exact (hpt _ fun h => hpn n (hmono (Nat.zero_le n) h)).preimage (hcont j)
  have hD : IsCompact (range p) :=
    hK.of_isClosed_subset (hcl _ subset_rfl) (range_subset_iff.2 hpK)
  have hdisc : IsDiscrete (range p) := by
    rw [isDiscrete_iff_discreteTopology]
    refine discreteTopology_iff_forall_isClosed.2 fun s => ?_
    have h1 : IsClosed (Subtype.val '' s : Set U) :=
      hcl _ (image_subset_iff.2 fun q _ => q.2)
    have := h1.preimage (continuous_subtype_val (p := (· ∈ range p)))
    rwa [preimage_image_eq _ Subtype.val_injective] at this
  have hfin := hD.finite hdisc
  choose idx hidx using hcover
  let N := hfin.toFinset.sup idx
  have hN : range p ⊆ range (ι N) := fun d hd =>
    hmono (Finset.le_sup (f := idx) (hfin.mem_toFinset.2 hd)) (hidx d)
  exact hpn N (hN ⟨N, rfl⟩)

/-- A map from any space whose image lies in the range of an embedding factors continuously
through it. -/
theorem exists_continuousMap_lift {C : Type*} [TopologicalSpace C] {n : ℕ}
    (he : IsEmbedding (ι n)) (g : C(C, U)) (hg : range g ⊆ range (ι n)) :
    ∃ h : C(C, X n), ι n ∘ h = g := by
  choose h hh using fun c => hg ⟨c, rfl⟩
  have : ι n ∘ h = g := funext hh
  exact ⟨⟨h, he.continuous_iff.2 (this ▸ g.continuous)⟩, this⟩

end Abstract

/-! ### Weak unions of closed inclusions -/

section Union

variable {Y : Type u} (S : ℕ → Set Y) [∀ n, TopologicalSpace (S n)]

theorem isClosed_union_iff (T : Set (Union S)) :
    IsClosed T ↔ ∀ n, IsClosed (toUnionOf S n ⁻¹' T) := by
  change IsClosed[⨆ n, TopologicalSpace.coinduced (toUnionOf S n) inferInstance] T ↔ _
  rw [isClosed_iSup_iff]
  exact forall_congr' fun n => isClosed_coinduced

omit [∀ n, TopologicalSpace (S n)] in
theorem toUnionOf_injective (n : ℕ) : Function.Injective (toUnionOf S n) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Union S => (z.1 : Y)) h)

/-- With `T₁` stages, points of the weak union are closed. -/
theorem union_isClosed_singleton [∀ n, T1Space (S n)] (p : Union S) : IsClosed ({p} : Set (Union S)) := by
  refine (isClosed_union_iff S _).2 fun n => ?_
  refine Set.Subsingleton.isClosed fun a ha b hb => toUnionOf_injective S n ?_
  exact (mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hb).symm

/-- **Compact smallness for weak unions.** If the stages are `T₁`, every compact subset of the
weak union lies in one stage. -/
theorem union_exists_stage_of_isCompact (hS : Monotone S) [∀ n, T1Space (S n)]
    {K : Set (Union S)} (hK : IsCompact K) : ∃ n, K ⊆ range (toUnionOf S n) :=
  exists_stage_of_isCompact (toUnionOf S) (fun T hT => (isClosed_union_iff S T).2 hT)
    (continuous_toUnionOf S) (fun {m n} h => by
      rintro _ ⟨z, rfl⟩
      exact ⟨inclLe hS h z, rfl⟩)
    (fun p => by
      obtain ⟨n, z, hz⟩ := toUnionOf_surjective S p
      exact ⟨n, z, hz⟩)
    (fun p _ => union_isClosed_singleton S p) hK

/-- **Compact smallness of sequential attachments.** For a sequence of closed inclusions of
Hausdorff spaces `S n ⊂ S (n + 1)` and the weak union `X_∞` with the final topology:
every compact subset of `X_∞` lies in one stage, and every continuous map from a compact space
factors continuously through one stage. (Finite generator domains and singular simplices are
compact domains.) -/
theorem compact_sequential_attachment_smallness (hS : Monotone S) [∀ n, T2Space (S n)]
    (hemb : ∀ n, IsClosedEmbedding (Set.inclusion (hS (Nat.le_succ n)))) :
    (∀ K : Set (Union S), IsCompact K → ∃ n, K ⊆ range (toUnionOf S n)) ∧
    ∀ (C : Type x) [TopologicalSpace C] [CompactSpace C] (g : C(C, Union S)),
      ∃ (n : ℕ) (h : C(C, S n)), toUnionOf S n ∘ h = g := by
  refine ⟨fun K hK => union_exists_stage_of_isCompact S hS hK, fun C _ _ g => ?_⟩
  obtain ⟨n, hn⟩ := union_exists_stage_of_isCompact S hS (isCompact_range g.continuous)
  obtain ⟨h, hh⟩ := exists_continuousMap_lift (toUnionOf S)
    (isClosedEmbedding_toUnionOf hS hemb n).isEmbedding g hn
  exact ⟨n, h, hh⟩

end Union

/-! ### The ordinary sequential colimit -/

section Colim

variable {X : ℕ → Type w} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- The composite `X m → X n` for `m ≤ n`. -/
def emb {m n : ℕ} (h : m ≤ n) (z : X m) : X n := Nat.leRecOn h (fun {k} (q : X k) => f k q) z

theorem emb_self {m : ℕ} (z : X m) : emb f (le_refl m) z = z := Nat.leRecOn_self z

theorem emb_succ {m n : ℕ} (h1 : m ≤ n) (h2 : m ≤ n + 1) (z : X m) :
    emb f h2 z = f n (emb f h1 z) := Nat.leRecOn_succ h1 z

theorem emb_trans {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k) (z : X m) :
    emb f (h1.trans h2) z = emb f h2 (emb f h1 z) := Nat.leRecOn_trans h1 h2 z

theorem emb_succ_left {m n : ℕ} (h1 : m ≤ n) (h2 : m + 1 ≤ n) (z : X m) :
    emb f h2 (f m z) = emb f h1 z := Nat.leRecOn_succ_left z h2

theorem emb_one {n : ℕ} (h : n ≤ n + 1) (z : X n) : emb f h z = f n z := by
  rw [emb_succ f le_rfl h, emb_self]

theorem continuous_emb {m n : ℕ} (h : m ≤ n) : Continuous (emb f h) := by
  induction n, h using Nat.le_induction with
  | base => exact continuous_id.congr fun z => (emb_self f z).symm
  | succ n hmn ih => exact ((f n).continuous.comp ih).congr fun z => (emb_succ f hmn _ z).symm

/-- The composite `X m → X n` as a continuous map. -/
def embC {m n : ℕ} (h : m ≤ n) : C(X m, X n) := ⟨emb f h, continuous_emb f h⟩

theorem injective_emb (hf : ∀ n, Function.Injective (f n)) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (emb f h) := by
  induction n, h using Nat.le_induction with
  | base => intro a b hab; rwa [emb_self, emb_self] at hab
  | succ n hmn ih =>
    intro a b hab
    rw [emb_succ f hmn, emb_succ f hmn] at hab
    exact ih (hf n hab)

theorem isClosedEmbedding_emb (hf : ∀ n, IsClosedEmbedding (f n)) {m n : ℕ} (h : m ≤ n) :
    IsClosedEmbedding (emb f h) := by
  induction n, h using Nat.le_induction with
  | base =>
    have : emb f (le_refl m) = id := funext (emb_self f)
    rw [this]; exact IsClosedEmbedding.id
  | succ n hmn ih =>
    have : emb f (Nat.le_succ_of_le hmn) = f n ∘ emb f hmn := funext (emb_succ f hmn _)
    rw [this]; exact (hf n).comp ih

/-- The colimit relation: two points are identified when they agree in some later stage. -/
def ColimRel (a b : Σ n, X n) : Prop :=
  ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k), emb f ha a.2 = emb f hb b.2

/-- The colimit setoid on `Σ n, X n`. -/
def colimSetoid : Setoid (Σ n, X n) where
  r := ColimRel f
  iseqv := by
    refine ⟨fun a => ⟨a.1, le_rfl, le_rfl, rfl⟩, fun ⟨k, ha, hb, h⟩ => ⟨k, hb, ha, h.symm⟩, ?_⟩
    rintro a b c ⟨k, ha, hb, h⟩ ⟨k', hb', hc, h'⟩
    refine ⟨max k k', ha.trans (le_max_left _ _), hc.trans (le_max_right _ _), ?_⟩
    calc emb f (ha.trans (le_max_left k k')) a.2
        = emb f (le_max_left k k') (emb f ha a.2) := emb_trans f _ _ _
      _ = emb f (le_max_left k k') (emb f hb b.2) := by rw [h]
      _ = emb f (le_max_right k k') (emb f hb' b.2) := by rw [← emb_trans, ← emb_trans]
      _ = emb f (le_max_right k k') (emb f hc c.2) := by rw [h']
      _ = emb f (hc.trans (le_max_right k k')) c.2 := (emb_trans f _ _ _).symm

/-- **The ordinary sequential colimit** `X_∞ = (Σ n, X n)/∼`, with the quotient topology, which is
the weak final topology of the stage maps. -/
abbrev Colim : Type w := Quotient (colimSetoid f)

/-- The stage map `X n → X_∞`. -/
def stage (n : ℕ) : C(X n, Colim f) :=
  ⟨fun z => Quotient.mk (colimSetoid f) ⟨n, z⟩, continuous_quotient_mk'.comp continuous_sigmaMk⟩

theorem stage_emb {m n : ℕ} (h : m ≤ n) (z : X m) : stage f n (emb f h z) = stage f m z :=
  Quotient.sound ⟨n, le_rfl, h, emb_self f _⟩

theorem stage_succ (n : ℕ) (z : X n) : stage f (n + 1) (f n z) = stage f n z := by
  rw [← emb_one f (Nat.le_succ n), stage_emb]

theorem stage_eq_iff (hf : ∀ n, Function.Injective (f n)) {m n : ℕ} (h : m ≤ n) (z : X m)
    (z' : X n) : stage f m z = stage f n z' ↔ emb f h z = z' := by
  constructor
  · intro e
    obtain ⟨k, ha, hb, hk⟩ := Quotient.exact e
    change emb f ha z = emb f hb z' at hk
    exact injective_emb f hf hb ((emb_trans f h hb z).symm.trans hk)
  · rintro rfl
    exact (stage_emb f h z).symm

theorem stage_surjective (p : Colim f) : ∃ n z, stage f n z = p := by
  induction p using Quotient.ind with
  | _ a => exact ⟨a.1, a.2, rfl⟩

theorem range_stage_mono {m n : ℕ} (h : m ≤ n) : range (stage f m) ⊆ range (stage f n) := by
  rintro _ ⟨z, rfl⟩
  exact ⟨emb f h z, stage_emb f h z⟩

theorem isQuotientMap_colim_mk : IsQuotientMap (Quotient.mk (colimSetoid f)) :=
  isQuotientMap_quotient_mk'

/-- Continuity out of the colimit is tested on the stages. -/
theorem continuous_colim_iff {Z : Type*} [TopologicalSpace Z] (g : Colim f → Z) :
    Continuous g ↔ ∀ n, Continuous (g ∘ stage f n) := by
  rw [(isQuotientMap_colim_mk f).continuous_iff, continuous_sigma_iff]
  rfl

theorem isClosed_colim_iff (T : Set (Colim f)) :
    IsClosed T ↔ ∀ n, IsClosed (stage f n ⁻¹' T) := by
  rw [← (isQuotientMap_colim_mk f).isClosed_preimage, isClosed_sigma_iff]
  rfl

theorem isOpen_colim_iff (T : Set (Colim f)) :
    IsOpen T ↔ ∀ n, IsOpen (stage f n ⁻¹' T) := by
  rw [← (isQuotientMap_colim_mk f).isOpen_preimage, isOpen_sigma_iff]
  rfl

/-- **Products with `I`.** `X_∞ × I` has the final topology of the stage products: homotopies
out of `X_∞` are exactly compatible jointly continuous stage homotopies. -/
theorem continuous_colim_homotopy_iff {Z : Type*} [TopologicalSpace Z] (H : Colim f × I → Z) :
    Continuous H ↔ ∀ n, Continuous fun p : X n × I => H (stage f n p.1, p.2) := by
  constructor
  · exact fun hH n => hH.comp ((stage f n).continuous.prodMap continuous_id)
  · intro h
    have hq := isQuotientMap_prodMap_id (T := I) (isQuotientMap_colim_mk f)
    rw [hq.continuous_iff]
    let e := Homeomorph.sigmaProdDistrib (ι := ℕ) (X := fun n => X n) (Y := I)
    have h2 : Continuous fun q : Σ n, X n × I => H (stage f q.1 q.2.1, q.2.2) :=
      continuous_sigma fun n => h n
    convert h2.comp e.continuous using 1
    funext ⟨⟨n, p⟩, t⟩
    rfl

/-- Maps out of the colimit from compatible maps on the stages. -/
def colimDesc {Z : Type*} [TopologicalSpace Z] (g : ∀ n, C(X n, Z))
    (hg : ∀ n z, g (n + 1) (f n z) = g n z) : C(Colim f, Z) where
  toFun := Quotient.lift (fun a : Σ n, X n => g a.1 a.2) (by
    have key : ∀ {m n} (h : m ≤ n) (z : X m), g n (emb f h z) = g m z := by
      intro m n h
      induction n, h using Nat.le_induction with
      | base => intro z; rw [emb_self]
      | succ n hmn ih => intro z; rw [emb_succ f hmn, hg, ih]
    rintro a b ⟨k, ha, hb, h⟩
    rw [← key ha, ← key hb, h])
  continuous_toFun := (continuous_colim_iff f _).2 fun n => (g n).continuous

/-- **Gluing homotopies.** Compatible stage homotopies glue uniquely to a homotopy on
`X_∞ × I`. -/
theorem colim_homotopy_glue {Z : Type*} [TopologicalSpace Z] (G : ∀ n, C(X n × I, Z))
    (hG : ∀ n z t, G (n + 1) (f n z, t) = G n (z, t)) :
    ∃! F : C(Colim f × I, Z), ∀ n z t, F (stage f n z, t) = G n (z, t) := by
  have key : ∀ {m n} (h : m ≤ n) (z : X m) t, G n (emb f h z, t) = G m (z, t) := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => intro z t; rw [emb_self]
    | succ n hmn ih => intro z t; rw [emb_succ f hmn, hG, ih]
  let F : Colim f × I → Z := fun q => Quotient.lift (fun a : Σ n, X n => G a.1 (a.2, q.2)) (by
    rintro a b ⟨k, ha, hb, h⟩
    rw [← key ha, ← key hb, h]) q.1
  have hF : Continuous F := (continuous_colim_homotopy_iff f F).2 fun n => (G n).continuous
  refine ⟨⟨F, hF⟩, fun n z t => rfl, fun F' hF' => ?_⟩
  ext ⟨p, t⟩
  obtain ⟨n, z, rfl⟩ := stage_surjective f p
  exact hF' n z t

/-! #### Stages are closed embeddings -/

theorem stage_injective (hf : ∀ n, Function.Injective (f n)) (n : ℕ) :
    Function.Injective (stage f n) := fun a b h => by
  rwa [stage_eq_iff f hf le_rfl, emb_self] at h

/-- **Each `X_r → X_∞` is a closed embedding** (with its original topology) when the maps
`X_n → X_{n+1}` are. -/
theorem isClosedEmbedding_stage (hf : ∀ n, IsClosedEmbedding (f n)) (n : ℕ) :
    IsClosedEmbedding (stage f n) := by
  have hinj : ∀ n, Function.Injective (f n) := fun n => (hf n).injective
  refine .of_continuous_injective_isClosedMap (stage f n).continuous (stage_injective f hinj n) ?_
  intro C hC
  rw [isClosed_colim_iff]
  intro m
  rcases le_total n m with h | h
  · have : stage f m ⁻¹' (stage f n '' C) = emb f h '' C := by
      ext z
      simp only [mem_preimage, mem_image]
      exact exists_congr fun c => and_congr_right fun _ => stage_eq_iff f hinj h c z
    rw [this]
    exact (isClosedEmbedding_emb f hf h).isClosedMap C hC
  · have : stage f m ⁻¹' (stage f n '' C) = emb f h ⁻¹' C := by
      ext z
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨c, hc, e⟩
        rwa [(stage_eq_iff f hinj h z c).1 e.symm]
      · intro hz
        exact ⟨_, hz, stage_emb f h z⟩
    rw [this]
    exact hC.preimage (continuous_emb f h)

/-! #### Compact smallness -/

/-- If every point of `X_{n+1}` not coming from `X_n` is closed, every point of `X_∞` outside the
zeroth stage is closed. -/
theorem colim_isClosed_singleton (hf : ∀ n, IsClosedEmbedding (f n))
    (hnew : ∀ n (z : X (n + 1)), z ∉ range (f n) → IsClosed ({z} : Set (X (n + 1))))
    (p : Colim f) (hp : p ∉ range (stage f 0)) : IsClosed ({p} : Set (Colim f)) := by
  classical
  have hinj : ∀ n, Function.Injective (f n) := fun n => (hf n).injective
  have hex : ∃ m, p ∈ range (stage f m) := by
    obtain ⟨n, z, hz⟩ := stage_surjective f p
    exact ⟨n, z, hz⟩
  obtain ⟨m, ⟨z, hz⟩, hmin⟩ : ∃ m, p ∈ range (stage f m) ∧ ∀ k < m, p ∉ range (stage f k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  subst hz
  cases m with
  | zero => exact absurd ⟨z, rfl⟩ hp
  | succ j =>
    have hzc : IsClosed ({z} : Set (X (j + 1))) := hnew j z fun ⟨q, hq⟩ =>
      hmin j (Nat.lt_succ_self j) ⟨q, by rw [← hq, stage_succ]⟩
    rw [isClosed_colim_iff]
    intro k
    rcases lt_or_ge k (j + 1) with hk | hk
    · have : stage f k ⁻¹' {stage f (j + 1) z} = ∅ :=
        eq_empty_of_forall_notMem fun q hq => hmin k hk ⟨q, hq⟩
      rw [this]; exact isClosed_empty
    · have : stage f k ⁻¹' {stage f (j + 1) z} = emb f hk '' {z} := by
        ext q
        simp only [mem_preimage, mem_singleton_iff, image_singleton]
        rw [eq_comm, stage_eq_iff f hinj hk, eq_comm]
      rw [this]
      exact (isClosedEmbedding_emb f hf hk).isClosedMap _ hzc

/-- **Compact smallness of the colimit.** If the maps are closed embeddings and newly added
points are closed, every compact subset of `X_∞` lies in one stage. No separation of `X_0` is
needed. -/
theorem colim_exists_stage_of_isCompact (hf : ∀ n, IsClosedEmbedding (f n))
    (hnew : ∀ n (z : X (n + 1)), z ∉ range (f n) → IsClosed ({z} : Set (X (n + 1))))
    {K : Set (Colim f)} (hK : IsCompact K) : ∃ n, K ⊆ range (stage f n) :=
  exists_stage_of_isCompact (fun n => stage f n) (fun T hT => (isClosed_colim_iff f T).2 hT)
    (fun n => (stage f n).continuous) (range_stage_mono f)
    (fun p => by obtain ⟨n, z, hz⟩ := stage_surjective f p; exact ⟨n, z, hz⟩)
    (colim_isClosed_singleton f hf hnew) hK

/-- **Maps from compact spaces factor continuously through a stage.** -/
theorem colim_exists_factor (hf : ∀ n, IsClosedEmbedding (f n))
    (hnew : ∀ n (z : X (n + 1)), z ∉ range (f n) → IsClosed ({z} : Set (X (n + 1))))
    {C : Type*} [TopologicalSpace C] [CompactSpace C] (g : C(C, Colim f)) :
    ∃ (n : ℕ) (h : C(C, X n)), (stage f n).comp h = g := by
  obtain ⟨n, hn⟩ := colim_exists_stage_of_isCompact f hf hnew (isCompact_range g.continuous)
  obtain ⟨h, hh⟩ := exists_continuousMap_lift (fun n => stage f n)
    (isClosedEmbedding_stage f hf n).isEmbedding g hn
  exact ⟨n, h, ContinuousMap.ext fun c => congrFun hh c⟩

/-! #### Sequences defined below and above a stage -/

/-- A sequence given by `below` up to `r` and by `step` afterwards. -/
def extSeq {P : ℕ → Sort*} (r : ℕ) (below : ∀ k, k ≤ r → P k) (step : ∀ k, P k → P (k + 1)) :
    ∀ k, P k
  | 0 => below 0 (Nat.zero_le r)
  | k + 1 => if h : k + 1 ≤ r then below (k + 1) h else step k (extSeq r below step k)

theorem extSeq_of_le {P : ℕ → Sort*} (r : ℕ) (below : ∀ k, k ≤ r → P k)
    (step : ∀ k, P k → P (k + 1)) {k : ℕ} (h : k ≤ r) : extSeq r below step k = below k h := by
  cases k with
  | zero => rfl
  | succ k => rw [extSeq, dite_eq_left h]

theorem extSeq_succ {P : ℕ → Sort*} (r : ℕ) (below : ∀ k, k ≤ r → P k)
    (step : ∀ k, P k → P (k + 1)) {k : ℕ} (h : ¬ k + 1 ≤ r) :
    extSeq r below step (k + 1) = step k (extSeq r below step k) := by
  rw [extSeq, dite_eq_right h]

/-! #### The HEP of each stage -/

/-- **Each `X_r → X_∞` has the HEP** when every `X_n → X_{n+1}` does: extend the homotopy stage by
stage and glue by the final topology of `X_∞ × I`. -/
theorem hasHEP_stage (hf : ∀ n, HasHEP.{x} (f n)) (r : ℕ) : HasHEP.{x} (stage f r) := by
  intro Z _ g H hH
  let P : ℕ → Type _ := fun k => {G : C(X k × I, Z) // ∀ z, G (z, 0) = g (stage f k z)}
  let below : ∀ k, k ≤ r → P k := fun k hk =>
    ⟨H.comp ((embC f hk).prodMap (ContinuousMap.id I)), fun z => by
      change H (emb f hk z, 0) = _
      rw [hH, stage_emb]⟩
  have hstep : ∀ k (G : P k), ∀ z, G.1 (z, 0) = (g.comp (stage f (k + 1))) (f k z) := by
    intro k G z
    rw [G.2]
    exact congrArg g (stage_succ f k z).symm
  let step : ∀ k, P k → P (k + 1) := fun k G =>
    ⟨Classical.choose (hf k Z (g.comp (stage f (k + 1))) G.1 (hstep k G)),
      (Classical.choose_spec (hf k Z (g.comp (stage f (k + 1))) G.1 (hstep k G))).1⟩
  let Gs := extSeq r below step
  have compat : ∀ k z t, (Gs (k + 1)).1 (f k z, t) = (Gs k).1 (z, t) := by
    intro k z t
    by_cases h : k + 1 ≤ r
    · simp only [Gs]
      rw [extSeq_of_le r below step h, extSeq_of_le r below step (Nat.le_of_succ_le h)]
      change H (emb f h (f k z), t) = H (emb f _ z, t)
      rw [emb_succ_left]
    · simp only [Gs]
      rw [extSeq_succ r below step h]
      exact (Classical.choose_spec (hf k Z (g.comp (stage f (k + 1))) _ (hstep k _))).2 z t
  obtain ⟨F, hF, -⟩ := colim_homotopy_glue f (fun k => (Gs k).1) compat
  refine ⟨F, fun p => ?_, fun z t => ?_⟩
  · obtain ⟨n, z, rfl⟩ := stage_surjective f p
    rw [hF]; exact (Gs n).2 z
  · rw [hF]
    simp only [Gs]
    rw [extSeq_of_le r below step le_rfl]
    change H (emb f le_rfl z, t) = H (z, t)
    rw [emb_self]

/-! #### Gluing compatible families of subsets -/

/-- The subset of `X_∞` glued from a compatible family of stage subsets. -/
def glueSet (W : ∀ n, Set (X n)) : Set (Colim f) := {p | ∃ n z, stage f n z = p ∧ z ∈ W n}

theorem preimage_glueSet (W : ∀ n, Set (X n)) (hW : ∀ n, f n ⁻¹' W (n + 1) = W n) (m : ℕ) :
    stage f m ⁻¹' glueSet f W = W m := by
  have key : ∀ {k n} (h : k ≤ n) (z : X k), emb f h z ∈ W n ↔ z ∈ W k := by
    intro k n h
    induction n, h using Nat.le_induction with
    | base => intro z; rw [emb_self]
    | succ n hmn ih =>
      intro z
      rw [emb_succ f hmn, ← mem_preimage, hW, ih]
  ext z
  constructor
  · rintro ⟨n, q, e, hq⟩
    obtain ⟨k, ha, hb, h⟩ := Quotient.exact e
    change emb f ha q = emb f hb z at h
    rw [← key hb, ← h, key ha]
    exact hq
  · intro hz
    exact ⟨m, z, rfl, hz⟩

/-! #### Hausdorffness -/

/-- **Open extension.** Disjoint open subsets of `P` extend along `j : P → Q` to disjoint open
subsets of `Q` with the given traces. -/
def HasOpenExt {P : Type*} {Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] (j : C(P, Q)) :
    Prop :=
  ∀ U V : Set P, IsOpen U → IsOpen V → Disjoint U V →
    ∃ U' V' : Set Q, IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧ j ⁻¹' U' = U ∧ j ⁻¹' V' = V

/-- **Hausdorff colimit.** If all stages are Hausdorff and disjoint open sets extend along every step, then `X_∞` is Hausdorff. -/
theorem t2Space_colim [∀ n, T2Space (X n)] (hext : ∀ n, HasOpenExt (f n)) : T2Space (Colim f) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨n, a, rfl⟩ := stage_surjective f p
  obtain ⟨m, b, rfl⟩ := stage_surjective f q
  set r := max n m
  rw [← stage_emb f (le_max_left n m) a, ← stage_emb f (le_max_right n m) b] at hpq ⊢
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation fun h => hpq (congrArg (stage f r) h)
  let P : ℕ → Type w := fun k =>
    {W : Set (X k) × Set (X k) // IsOpen W.1 ∧ IsOpen W.2 ∧ Disjoint W.1 W.2}
  let below : ∀ k, k ≤ r → P k := fun k hk =>
    ⟨(emb f hk ⁻¹' U, emb f hk ⁻¹' V), hU.preimage (continuous_emb f hk),
      hV.preimage (continuous_emb f hk), hUV.preimage _⟩
  let step : ∀ k, P k → P (k + 1) := fun k W =>
    ⟨(Classical.choose (hext k W.1.1 W.1.2 W.2.1 W.2.2.1 W.2.2.2),
      Classical.choose (Classical.choose_spec (hext k W.1.1 W.1.2 W.2.1 W.2.2.1 W.2.2.2))),
      (Classical.choose_spec (Classical.choose_spec
        (hext k W.1.1 W.1.2 W.2.1 W.2.2.1 W.2.2.2))).1,
      (Classical.choose_spec (Classical.choose_spec
        (hext k W.1.1 W.1.2 W.2.1 W.2.2.1 W.2.2.2))).2.1,
      (Classical.choose_spec (Classical.choose_spec
        (hext k W.1.1 W.1.2 W.2.1 W.2.2.1 W.2.2.2))).2.2.1⟩
  let Ws := extSeq r below step
  have compat : ∀ k, f k ⁻¹' (Ws (k + 1)).1.1 = (Ws k).1.1 ∧
      f k ⁻¹' (Ws (k + 1)).1.2 = (Ws k).1.2 := by
    intro k
    by_cases h : k + 1 ≤ r
    · simp only [Ws]
      rw [extSeq_of_le r below step h, extSeq_of_le r below step (Nat.le_of_succ_le h)]
      constructor
      · ext z
        exact Iff.of_eq (congrArg (· ∈ U) (emb_succ_left f (Nat.le_of_succ_le h) h z))
      · ext z
        exact Iff.of_eq (congrArg (· ∈ V) (emb_succ_left f (Nat.le_of_succ_le h) h z))
    · simp only [Ws]
      rw [extSeq_succ r below step h]
      exact (Classical.choose_spec (Classical.choose_spec (hext k _ _
        (extSeq r below step k).2.1 (extSeq r below step k).2.2.1
        (extSeq r below step k).2.2.2))).2.2.2
  have hr : (Ws r).1 = (U, V) := by
    simp only [Ws]
    rw [extSeq_of_le r below step le_rfl]
    change (emb f le_rfl ⁻¹' U, emb f le_rfl ⁻¹' V) = (U, V)
    have : emb f (le_refl r) = id := funext (emb_self f)
    rw [this]; rfl
  have p1 := preimage_glueSet f (fun k => (Ws k).1.1) fun k => (compat k).1
  have p2 := preimage_glueSet f (fun k => (Ws k).1.2) fun k => (compat k).2
  refine ⟨glueSet f (fun k => (Ws k).1.1), glueSet f (fun k => (Ws k).1.2), ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_colim_iff f _).2 fun k => by rw [p1]; exact (Ws k).2.1
  · exact (isOpen_colim_iff f _).2 fun k => by rw [p2]; exact (Ws k).2.2.1
  · rw [← mem_preimage, p1, hr]; exact haU
  · rw [← mem_preimage, p2, hr]; exact hbV
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, z, rfl, hz⟩ h2
    have : z ∈ stage f k ⁻¹' glueSet f (fun k => (Ws k).1.2) := h2
    rw [p2] at this
    exact Set.disjoint_left.1 (Ws k).2.2.2 hz this

/-! #### Compact generation and weak Hausdorffness -/

/-- **Compactly generated colimit.** -/
theorem uCompactlyGeneratedSpace_colim [∀ n, UCompactlyGeneratedSpace.{x} (X n)] :
    UCompactlyGeneratedSpace.{x} (Colim f) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{x} (Quotient (colimSetoid f)))

/-- **Weak Hausdorff colimit.** If every stage is weak Hausdorff and the maps are closed
embeddings, `X_∞` is weak Hausdorff: a compact Hausdorff image lies in, and is closed in, one
stage, which is closed in `X_∞`. -/
theorem isWeakHausdorff_colim (hf : ∀ n, IsClosedEmbedding (f n))
    (hWH : ∀ n, IsWeakHausdorff (X n)) : IsWeakHausdorff (Colim f) := by
  intro K g
  have hnew : ∀ n (z : X (n + 1)), z ∉ range (f n) → IsClosed ({z} : Set (X (n + 1))) :=
    fun n z _ => by
      have := (hWH (n + 1)).t1Space
      exact isClosed_singleton
  obtain ⟨n, h, hh⟩ := colim_exists_factor f hf hnew g
  have : range g = stage f n '' range h := by
    rw [← hh, ContinuousMap.coe_comp, range_comp]
  rw [this]
  exact (isClosedEmbedding_stage f hf n).isClosedMap _ ((hWH n) K h)

/-! #### Well-pointedness -/

/-- An HEP map makes its range an HEP subspace. -/
theorem hasHEP_incl_range_seq {A : Type*} {B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (j : C(A, B)) (h : HasHEP.{x} j) : HasHEP.{x} (NDR.incl (range j)) := by
  intro Z _ g H hH
  let φ : C(A, range j) := ⟨rangeFactorization j, j.continuous.subtype_mk _⟩
  obtain ⟨G, hG0, hG⟩ := h Z g (H.comp (φ.prodMap (ContinuousMap.id I))) fun a => hH (φ a)
  refine ⟨G, hG0, ?_⟩
  rintro ⟨_, a, rfl⟩ t
  exact hG a t

/-- **Well-pointed colimit.** If `X_0` is well-pointed at `x₀`, `X_∞` is well-pointed at its
image. -/
theorem isClosedHEP_singleton_colim (hf : ∀ n, IsClosedEmbedding (f n))
    (hh : ∀ n, HasHEP.{w} (f n)) (x₀ : X 0) (h : IsClosedHEP.{w} ({x₀} : Set (X 0))) :
    IsClosedHEP.{x} ({stage f 0 x₀} : Set (Colim f)) := by
  have hR : IsClosedHEP.{w} (range (stage f 0)) :=
    ⟨(isClosedEmbedding_stage f hf 0).isClosed_range, hasHEP_incl_range_seq _ (hasHEP_stage f hh 0)⟩
  let e := (isClosedEmbedding_stage f hf 0).isEmbedding.toHomeomorph
  have hT : IsClosedHEP.{w}
      (Subtype.val ⁻¹' {stage f 0 x₀} : Set (range (stage f 0))) := by
    refine isClosedHEP_of_homeomorph e (T := {x₀}) ?_ (ndr_of_closed_hep h).some.isClosedHEP
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    exact (stage_injective f (fun n => (hf n).injective) 0).eq_iff
  exact isClosedHEP_trans (by rintro _ rfl; exact ⟨x₀, rfl⟩) hR hT

end Colim

/-! ### Attachment steps -/

section Steps

/-- `j : P → Q` is an **attachment step**: up to a homeomorphism of `Q`, it is the base inclusion
`X → X ∪ ⊔ B_i` of an attachment of a family of relative CW pairs in Hausdorff ambient spaces. -/
def IsAttachStep {P : Type w} {Q : Type x} [TopologicalSpace P] [TopologicalSpace Q]
    (j : C(P, Q)) : Prop :=
  ∃ (ι : Type u) (Z : ι → Type v) (_ : ∀ i, TopologicalSpace (Z i)) (_ : ∀ i, T2Space (Z i))
    (Bs As : ∀ i, Set (Z i)) (_ : ∀ i, RelCWComplex (Bs i) (As i)) (hAB : ∀ i, As i ⊆ Bs i)
    (a : ∀ i, C(As i, P)) (e : Q ≃ₜ Attach hAB a), ∀ z, e (j z) = inBase hAB a z

/-- An attachment step whose bases `A_i` are compactly generated. -/
def IsCGAttachStep {P : Type w} {Q : Type x} [TopologicalSpace P] [TopologicalSpace Q]
    (j : C(P, Q)) : Prop :=
  ∃ (ι : Type u) (Z : ι → Type v) (_ : ∀ i, TopologicalSpace (Z i)) (_ : ∀ i, T2Space (Z i))
    (Bs As : ∀ i, Set (Z i)) (_ : ∀ i, RelCWComplex (Bs i) (As i))
    (_ : ∀ i, UCompactlyGeneratedSpace.{max u v} (As i)) (hAB : ∀ i, As i ⊆ Bs i)
    (a : ∀ i, C(As i, P)) (e : Q ≃ₜ Attach hAB a), ∀ z, e (j z) = inBase hAB a z

theorem IsCGAttachStep.isAttachStep {P : Type w} {Q : Type x} [TopologicalSpace P]
    [TopologicalSpace Q] {j : C(P, Q)} (h : IsCGAttachStep.{u, v} j) : IsAttachStep.{u, v} j := by
  obtain ⟨ι, Z, i1, i2, Bs, As, i3, -, hAB, a, e, he⟩ := h
  exact ⟨ι, Z, i1, i2, Bs, As, i3, hAB, a, e, he⟩

section AttachProps

variable {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
  {Bs As : ∀ i, Set (Z i)} [∀ i, RelCWComplex (Bs i) (As i)]
  {X : Type w} [TopologicalSpace X] (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X))

omit [∀ i, RelCWComplex (Bs i) (As i)] in
/-- **Newly attached points are closed** (no separation of `X` is needed). -/
theorem isClosed_singleton_attach_of_notMem (p : Attach hAB a) (hp : p ∉ range (inBase hAB a)) :
    IsClosed ({p} : Set (Attach hAB a)) := by
  rcases Pushout.cases p with ⟨z, rfl⟩ | ⟨b, hb, rfl⟩
  · exact absurd ⟨z, rfl⟩ hp
  rw [← Pushout.isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
  refine ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' (Pushout.mk ⁻¹' {Pushout.inB (sigmaAttach hAB a) b}) =
        ({b} : Set (Σ i, Bs i)) := by
      ext b'
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => (Pushout.eq_of_inB_eq hb h.symm).symm, fun h => h ▸ rfl⟩
    rw [this]; exact isClosed_singleton
  · have : Sum.inr ⁻¹' (Pushout.mk ⁻¹' {Pushout.inB (sigmaAttach hAB a) b}) =
        (∅ : Set X) := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      exact hb (Pushout.inB_eq_inX_iff.1 h.symm).1
    rw [this]; exact isClosed_empty

/-- **Open extension along an attachment**, by the NDR halos of the bases. -/
theorem hasOpenExt_inBase : HasOpenExt (inBase hAB a) := by
  obtain ⟨D⟩ := ndr_of_closed_hep (isClosedHEP_sigmaBase.{u, v, max u v} Bs As)
  intro U V hU hV hUV
  refine ⟨Pushout.mkSet (Pushout.haloSet D U) U (Pushout.mem_haloSet_iff D U),
    Pushout.mkSet (Pushout.haloSet D V) V (Pushout.mem_haloSet_iff D V),
    Pushout.isOpen_mkSet _ (Pushout.isOpen_haloSet D hU) hU,
    Pushout.isOpen_mkSet _ (Pushout.isOpen_haloSet D hV) hV,
    Pushout.disjoint_mkSet _ _ (Pushout.disjoint_haloSet D hUV) hUV, rfl, rfl⟩

end AttachProps

variable {P : Type w} {Q : Type x} [TopologicalSpace P] [TopologicalSpace Q] {j : C(P, Q)}

theorem hasHEP_homeomorph {B : Type*} {C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    (e : B ≃ₜ C) : HasHEP.{y} (e : C(B, C)) := by
  intro W _ g H hH
  refine ⟨H.comp ((e.symm : C(C, B)).prodMap (ContinuousMap.id I)), fun c => ?_, fun b t => ?_⟩
  · change H (e.symm c, 0) = g c
    rw [hH]; simp
  · change H (e.symm (e b), t) = H (b, t)
    rw [e.symm_apply_apply]

/-- An attachment step has the HEP. -/
theorem IsAttachStep.hasHEP (h : IsAttachStep.{u, v} j) : HasHEP.{y} j := by
  obtain ⟨ι, Z, _, _, Bs, As, _, hAB, a, e, he⟩ := h
  have hj : j = (e.symm : C(Attach hAB a, Q)).comp (inBase hAB a) := by
    ext z
    change j z = e.symm (inBase hAB a z)
    rw [← he, e.symm_apply_apply]
  rw [hj]; exact HasHEP.comp' (hasHEP_inBase hAB a) (hasHEP_homeomorph e.symm)

/-- The properties of an attachment step used for sequential colimits. -/
theorem IsAttachStep.props (h : IsAttachStep.{u, v} j) :
    IsClosedEmbedding j ∧
      (∀ q, q ∉ range j → IsClosed ({q} : Set Q)) ∧ HasOpenExt j ∧
      (T2Space P → T2Space Q) := by
  obtain ⟨ι, Z, _, _, Bs, As, _, hAB, a, e, he⟩ := h
  have hj : j = (e.symm : C(Attach hAB a, Q)).comp (inBase hAB a) := by
    ext z
    change j z = e.symm (inBase hAB a z)
    rw [← he, e.symm_apply_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hj]; exact e.symm.isClosedEmbedding.comp (isClosedEmbedding_inBase hAB a)
  · intro q hq
    have hq' : e q ∉ range (inBase hAB a) := by
      rintro ⟨z, hz⟩
      exact hq ⟨z, by rw [← e.symm_apply_apply (j z), he, hz, e.symm_apply_apply]⟩
    have := (isClosed_singleton_attach_of_notMem hAB a (e q) hq').preimage e.continuous
    rwa [show e ⁻¹' {e q} = {q} from by ext; simp [e.injective.eq_iff]] at this
  · intro U V hU hV hUV
    obtain ⟨U', V', hU', hV', hd, h1, h2⟩ := hasOpenExt_inBase hAB a U V hU hV hUV
    refine ⟨e ⁻¹' U', e ⁻¹' V', hU'.preimage e.continuous, hV'.preimage e.continuous,
      hd.preimage _, ?_, ?_⟩
    · rw [← h1]; ext z; simp [he]
    · rw [← h2]; ext z; simp [he]
  · intro _
    have := t2Space_attach hAB a
    exact e.isEmbedding.t2Space

/-- An attachment step with compactly generated bases preserves compact generation. -/
theorem IsCGAttachStep.uCompactlyGeneratedSpace (h : IsCGAttachStep.{u, v} j)
    [UCompactlyGeneratedSpace.{w} P] : UCompactlyGeneratedSpace.{max u v w} Q := by
  obtain ⟨ι, Z, _, _, Bs, As, _, _, hAB, a, e, he⟩ := h
  have := uCompactlyGeneratedSpace_attach hAB a
  exact uCompactlyGeneratedSpace_of_coinduced e.symm.continuous e.symm.isQuotientMap.eq_coinduced

/-- An attachment step with compactly generated bases preserves weak Hausdorffness of a
compactly generated space. -/
theorem IsCGAttachStep.isWeakHausdorff {P Q : Type (max u v)} [TopologicalSpace P]
    [TopologicalSpace Q] {j : C(P, Q)} (h : IsCGAttachStep.{u, v} j)
    [UCompactlyGeneratedSpace.{max u v} P] (hP : IsWeakHausdorff P) : IsWeakHausdorff Q := by
  obtain ⟨ι, Z, _, _, Bs, As, _, _, hAB, a, e, he⟩ := h
  have hA := isWeakHausdorff_attach hAB a hP
  intro K g
  have := hA K ((e : C(Q, Attach hAB a)).comp g)
  have h3 : range g = e ⁻¹' range ((e : C(Q, Attach hAB a)).comp g) := by
    rw [ContinuousMap.coe_comp, range_comp]; exact (e.preimage_image _).symm
  rw [h3]
  exact this.preimage e.continuous

/-- **Disk attachments are attachment steps** (with compactly generated bases). -/
theorem isCGAttachStep_diskAttach {ι : Type u} (n : ι → ℕ) {X : Type w} [TopologicalSpace X]
    (a : ∀ i, C(Metric.sphere (0 : Fin (n i) → ℝ) 1, X)) :
    IsCGAttachStep.{u, 0} (inBase (Z := fun i => Fin (n i) → ℝ)
      (Bs := fun _ => Metric.closedBall 0 1) (As := fun _ => Metric.sphere 0 1)
      (fun _ => Metric.sphere_subset_closedBall) a) :=
  ⟨ι, fun i => Fin (n i) → ℝ, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => Metric.closedBall 0 1, fun _ => Metric.sphere 0 1, fun i => diskRelCW (n i),
    fun _ => inferInstance, fun _ => Metric.sphere_subset_closedBall, a, Homeomorph.refl _,
    fun _ => rfl⟩

end Steps

/-! ### Sequences of attachments -/

section Sequences

variable {X : ℕ → Type (max u v)} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- **Topology of closed sequential attachments.** For a sequence `X_0 → X_1 → ⋯` of actual
attachments of relative CW pairs, with `X_∞ = Colim f` carrying the weak final topology:
1. each `X_r → X_∞` is a closed embedding (with its original topology) with the HEP;
2. every compact subset of `X_∞` lies in some stage, and every continuous map from a compact
   space factors continuously through a stage (no separation of `X_0` is required);
3. `X_∞` is Hausdorff if `X_0` is;
4. `X_∞ × I` has the final topology of the stage products, so compatible stage homotopies glue
   uniquely;
5. a well-pointed `X_0` gives a well-pointed `X_∞`.
Compact generation and weak Hausdorffness are `cw_closed_sequential_attachment_cgwh`; disk
attachments are attachment steps by `isCGAttachStep_diskAttach`. -/
theorem cw_closed_sequential_attachment_topology (hstep : ∀ n, IsAttachStep.{u, v} (f n)) :
    (∀ r, IsClosedEmbedding (stage f r) ∧ HasHEP.{y} (stage f r)) ∧
    (∀ K : Set (Colim f), IsCompact K → ∃ n, K ⊆ range (stage f n)) ∧
    (∀ (C : Type y) [TopologicalSpace C] [CompactSpace C] (g : C(C, Colim f)),
      ∃ (n : ℕ) (h : C(C, X n)), (stage f n).comp h = g) ∧
    (T2Space (X 0) → T2Space (Colim f)) ∧
    (∀ {W : Type y} [TopologicalSpace W] (H : Colim f × I → W),
      Continuous H ↔ ∀ n, Continuous fun p : X n × I => H (stage f n p.1, p.2)) ∧
    (∀ {W : Type y} [TopologicalSpace W] (G : ∀ n, C(X n × I, W)),
      (∀ n z t, G (n + 1) (f n z, t) = G n (z, t)) →
      ∃! F : C(Colim f × I, W), ∀ n z t, F (stage f n z, t) = G n (z, t)) ∧
    (∀ x₀ : X 0, IsClosedHEP.{max u v} ({x₀} : Set (X 0)) →
      IsClosedHEP.{y} ({stage f 0 x₀} : Set (Colim f))) := by
  have hemb : ∀ n, IsClosedEmbedding (f n) := fun n => (hstep n).props.1
  have hnew : ∀ n (z : X (n + 1)), z ∉ range (f n) → IsClosed ({z} : Set (X (n + 1))) :=
    fun n => (hstep n).props.2.1
  refine ⟨fun r => ⟨isClosedEmbedding_stage f hemb r,
      hasHEP_stage f (fun n => (hstep n).hasHEP) r⟩,
    fun K hK => colim_exists_stage_of_isCompact f hemb hnew hK,
    fun C _ _ g => colim_exists_factor f hemb hnew g, fun h0 => ?_,
    fun H => continuous_colim_homotopy_iff f H, fun G hG => colim_homotopy_glue f G hG,
    fun x₀ h => isClosedHEP_singleton_colim f hemb (fun n => (hstep n).hasHEP) x₀ h⟩
  have hT2 : ∀ n, T2Space (X n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hstep n).props.2.2.2 ih
  exact t2Space_colim f fun n => (hstep n).props.2.2.1

/-- **Topology of closed sequential attachments, CGWH part.** For a sequence of attachments with
compactly generated bases: `X_∞` is compactly generated when `X_0` is, and weak Hausdorff when
`X_0` is compactly generated weak Hausdorff; then the ordinary colimit `X_∞` is already CGWH,
hence is the colimit in compactly generated weak Hausdorff spaces. -/
theorem cw_closed_sequential_attachment_cgwh (hstep : ∀ n, IsCGAttachStep.{u, v} (f n))
    [UCompactlyGeneratedSpace.{max u v} (X 0)] :
    UCompactlyGeneratedSpace.{max u v} (Colim f) ∧
    (IsWeakHausdorff (X 0) → IsWeakHausdorff (Colim f)) := by
  have hCG : ∀ n, UCompactlyGeneratedSpace.{max u v} (X n) := by
    intro n
    induction n with
    | zero => infer_instance
    | succ n ih => exact (hstep n).uCompactlyGeneratedSpace
  refine ⟨uCompactlyGeneratedSpace_colim f, fun h0 => ?_⟩
  have hWH : ∀ n, IsWeakHausdorff (X n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hstep n).isWeakHausdorff ih
  exact isWeakHausdorff_colim f (fun n => (hstep n).isAttachStep.props.1) hWH

end Sequences

end StableAdams.ArithmeticFractureSquare.CWHEP
