module

public import StableAdams.Topology.Homotopy.Telescope.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd

@[expose] public section

/-!
# Telescope and weak-union final topologies
-/

open unitInterval Topology

universe u

namespace StableAdams.ArithmeticFractureSquare.Telescope

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {f : ∀ n, C(X n, X (n + 1))}

/-- The quotient map `∐ₙ Xₙ × I → T(X)`. -/
def tmk : (Σ n, X n × I) → Tel X f := Quot.mk _

theorem isQuotientMap_tmk : IsQuotientMap (tmk (X := X) (f := f)) := isQuotientMap_quot_mk

/-- The strip `k` factors through the prefix `T_{k+1}`. -/
theorem strip_eq_prefixIncl (k : ℕ) (p : X k × I) :
    strip (f := f) k p = prefixIncl (k + 1) (Quot.mk _ (Sum.inl ⟨⟨k, by omega⟩, p⟩)) := rfl

/-- Homotopies out of the telescope are compatible jointly continuous strip homotopies. -/
theorem continuous_homotopy_iff {Z : Type*} [TopologicalSpace Z] (H : Tel X f × I → Z) :
    Continuous H ↔ ∀ n, Continuous fun p : (X n × I) × I => H (strip n p.1, p.2) := by
  constructor
  · intro hH n
    exact hH.comp ((strip n).continuous.prodMap continuous_id)
  · intro h
    have hq := isQuotientMap_prodMap_id (T := I) (isQuotientMap_tmk (X := X) (f := f))
    rw [hq.continuous_iff]
    have : Continuous fun p : (Σ n, X n × I) × I => H (tmk p.1, p.2) := by
      let e := Homeomorph.sigmaProdDistrib (ι := ℕ) (X := fun n => X n × I) (Y := I)
      have h2 : Continuous fun q : Σ n, (X n × I) × I => H (strip q.1 q.2.1, q.2.2) :=
        continuous_sigma fun n => h n
      convert h2.comp e.continuous using 1
      funext ⟨⟨n, p⟩, t⟩
      rfl
    exact this

theorem height_prefixIncl_le (n : ℕ) (t : Prefix X f n) : height (prefixIncl (f := f) n t) ≤ n := by
  induction t using Quot.ind with
  | mk p =>
    rcases p with ⟨⟨k, hk⟩, x, s⟩ | x
    · change (k : ℝ) + s ≤ n
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      linarith [s.2.2]
    · exact (height_prefixIncl_last n x).le

/-! ### Prefixes are closed embeddings -/

open Classical in
/-- Normal form of a representative: a top point `(n, x, 1)` is moved to `(n + 1, uₙ x, 0)`. -/
noncomputable def nf (f : ∀ n, C(X n, X (n + 1))) (p : Σ n, X n × I) : Σ n, X n × I :=
  if p.2.2 = 1 then ⟨p.1 + 1, f p.1 p.2.1, 0⟩ else p

theorem nf_rel (p q : Σ n, X n × I) (h : Rel X f p q) : nf f p = nf f q := by
  rcases h with ⟨n, x⟩
  simp [nf]

theorem tmk_nf (p : Σ n, X n × I) : tmk (f := f) (nf f p) = tmk p := by
  unfold nf
  split_ifs with h
  · obtain ⟨n, x, s⟩ := p
    simp only at h
    subst h
    exact (Quot.sound (Rel.glue n x)).symm
  · rfl

theorem tmk_eq_iff (p q : Σ n, X n × I) : tmk (f := f) p = tmk q ↔ nf f p = nf f q := by
  constructor
  · intro h
    have := congrArg (Quot.lift (nf f) (nf_rel (f := f))) h
    exact this
  · intro h
    rw [← tmk_nf p, h, tmk_nf]

variable (n : ℕ)

/-- The representative in the telescope of a prefix representative. -/
def embed : ((Σ k : Fin n, X k × I) ⊕ X n) → Σ k, X k × I
  | Sum.inl ⟨k, p⟩ => ⟨k, p⟩
  | Sum.inr x => ⟨n, x, 0⟩

theorem prefixIncl_mk (a : (Σ k : Fin n, X k × I) ⊕ X n) :
    prefixIncl (f := f) n (Quot.mk _ a) = tmk (embed n a) := by
  rcases a with ⟨k, p⟩ | x <;> rfl

omit [∀ n, TopologicalSpace (X n)] in
theorem embed_injective : Function.Injective (embed (X := X) n) := by
  rintro (⟨⟨k, hk⟩, p⟩ | x) (⟨⟨k', hk'⟩, p'⟩ | x') h
  · simp only [embed, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq] at h
    subst h
    rfl
  · simp only [embed, Sigma.mk.injEq] at h
    omega
  · simp only [embed, Sigma.mk.injEq] at h
    omega
  · simp only [embed, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
    rw [h.1]

open Classical in
/-- Normal form of a prefix representative. -/
noncomputable def pnf (f : ∀ n, C(X n, X (n + 1))) :
    ((Σ k : Fin n, X k × I) ⊕ X n) → ((Σ k : Fin n, X k × I) ⊕ X n)
  | Sum.inl ⟨⟨k, hk⟩, x, s⟩ =>
    if s = 1 then
      if h : k + 1 < n then Sum.inl ⟨⟨k + 1, h⟩, f k x, 0⟩
      else Sum.inr ((show k + 1 = n by omega) ▸ f k x)
    else Sum.inl ⟨⟨k, hk⟩, x, s⟩
  | Sum.inr x => Sum.inr x

theorem mk_pnf (a : (Σ k : Fin n, X k × I) ⊕ X n) :
    (Quot.mk (PrefixRel X f n) (pnf n f a)) = Quot.mk _ a := by
  rcases a with ⟨⟨k, hk⟩, x, s⟩ | x
  · simp only [pnf]
    split_ifs with h1 h2
    · subst h1
      exact (Quot.sound (PrefixRel.glue k h2 x)).symm
    · subst h1
      exact (Quot.sound (PrefixRel.last k (by omega) x)).symm
    · rfl
  · rfl

theorem nf_embed (a : (Σ k : Fin n, X k × I) ⊕ X n) :
    nf f (embed n a) = embed n (pnf n f a) := by
  rcases a with ⟨⟨k, hk⟩, x, s⟩ | x
  · by_cases h1 : s = 1
    · by_cases h2 : k + 1 < n
      · simp [nf, pnf, embed, h1, h2]; rfl
      · have hkn : k + 1 = n := by omega
        subst hkn
        simp [nf, pnf, embed, h1]; rfl
    · simp [nf, pnf, embed, h1]
  · simp [embed, nf, pnf]

theorem prefixIncl_injective : Function.Injective (prefixIncl (f := f) n) := by
  intro u v h
  induction u using Quot.ind with | mk a => ?_
  induction v using Quot.ind with | mk b => ?_
  rw [prefixIncl_mk, prefixIncl_mk, tmk_eq_iff, nf_embed, nf_embed] at h
  rw [← mk_pnf n a, ← mk_pnf n b, embed_injective n h]

/-- The quotient map onto the prefix `Tₙ`. -/
def pmk : ((Σ k : Fin n, X k × I) ⊕ X n) → Prefix X f n := Quot.mk _

theorem continuous_pmk : Continuous (pmk (f := f) n) := continuous_quot_mk

theorem height_tmk (k : ℕ) (p : X k × I) : height (tmk (f := f) ⟨k, p⟩) = k + p.2 := rfl

theorem prefixIncl_isClosedMap : IsClosedMap (prefixIncl (f := f) n) := by
  intro C hC
  rw [← isQuotientMap_tmk.isClosed_preimage, isClosed_sigma_iff]
  intro k
  rcases lt_trichotomy k n with hk | rfl | hk
  · have : Sigma.mk k ⁻¹' (tmk (f := f) ⁻¹' (prefixIncl n '' C)) =
        (fun p : X k × I => pmk (f := f) n (Sum.inl ⟨⟨k, hk⟩, p⟩)) ⁻¹' C := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨c, hc, hcp⟩
        have : c = pmk n (Sum.inl ⟨⟨k, hk⟩, p⟩) :=
          prefixIncl_injective n (hcp.trans (prefixIncl_mk n (Sum.inl ⟨⟨k, hk⟩, p⟩)).symm)
        exact this ▸ hc
      · intro hp
        exact ⟨_, hp, prefixIncl_mk n _⟩
    change IsClosed (Sigma.mk k ⁻¹' (tmk (f := f) ⁻¹' (prefixIncl n '' C)))
    rw [this]
    have hcont : Continuous (fun p : X k × I => pmk (f := f) n (Sum.inl ⟨⟨k, hk⟩, p⟩)) :=
      (continuous_pmk n).comp (continuous_inl.comp continuous_sigmaMk)
    exact hC.preimage hcont
  · have : Sigma.mk k ⁻¹' (tmk (f := f) ⁻¹' (prefixIncl k '' C)) =
        {p : X k × I | p.2 = 0} ∩
          (fun p : X k × I => pmk (f := f) k (Sum.inr p.1)) ⁻¹' C := by
      ext ⟨x, s⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨c, hc, hcp⟩
        have hs : s = 0 := by
          have h1 := height_prefixIncl_le (f := f) k c
          rw [hcp, height_tmk] at h1
          exact Subtype.ext (le_antisymm (by simpa using h1) s.2.1)
        subst hs
        refine ⟨rfl, ?_⟩
        have : c = pmk k (Sum.inr x) :=
          prefixIncl_injective k (hcp.trans (prefixIncl_mk k (Sum.inr x)).symm)
        exact this ▸ hc
      · rintro ⟨rfl, hx⟩
        exact ⟨_, hx, prefixIncl_mk k _⟩
    change IsClosed (Sigma.mk k ⁻¹' (tmk (f := f) ⁻¹' (prefixIncl k '' C)))
    rw [this]
    exact (isClosed_eq continuous_snd continuous_const).inter
      (hC.preimage ((continuous_pmk k).comp (continuous_inr.comp continuous_fst)))
  · have : Sigma.mk k ⁻¹' (tmk (f := f) ⁻¹' (prefixIncl n '' C)) = ∅ := by
      ext ⟨x, s⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, -, hcp⟩
      have h1 := height_prefixIncl_le (f := f) n c
      rw [hcp, height_tmk] at h1
      have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
      linarith [s.2.1]
    change IsClosed (Sigma.mk k ⁻¹' (tmk (f := f) ⁻¹' (prefixIncl n '' C)))
    rw [this]
    exact isClosed_empty

/-- Every finite prefix, with its quotient topology, is a closed subspace of the telescope. -/
theorem isClosedEmbedding_prefixIncl : IsClosedEmbedding (prefixIncl (f := f) n) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (prefixIncl n).continuous
    (prefixIncl_injective n) (prefixIncl_isClosedMap n)

/-! ### Weak unions -/

section Union

variable {Y : Type u} (S : ℕ → Set Y) [∀ n, TopologicalSpace (S n)]

/-- The evaluation `Σₙ Xₙ → X_∞`. -/
def unionEval : (Σ n, S n) → Union S := fun p => toUnionOf S p.1 p.2

omit [∀ n, TopologicalSpace (S n)] in
theorem toUnionOf_surjective (y : Union S) : ∃ n x, toUnionOf S n x = y := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  exact ⟨n, ⟨y, hn⟩, rfl⟩

theorem continuous_unionEval : Continuous (unionEval S) :=
  continuous_sigma fun n => continuous_toUnionOf S n

/-- `X_∞` is the quotient of `∐ₙ Xₙ` identifying common points. -/
theorem isQuotientMap_unionEval : IsQuotientMap (unionEval S) := by
  refine ⟨⟨le_antisymm ?_ (continuous_iff_coinduced_le.mp (continuous_unionEval S))⟩, fun y => ?_⟩
  · intro U hU
    rw [isOpen_coinduced] at hU
    refine isOpen_iSup_iff.mpr fun n => ?_
    rw [isOpen_coinduced]
    exact isOpen_sigma_iff.mp hU n
  · obtain ⟨n, x, rfl⟩ := toUnionOf_surjective S y
    exact ⟨⟨n, x⟩, rfl⟩

theorem continuous_union_iff {Z : Type*} [TopologicalSpace Z] (g : Union S → Z) :
    Continuous g ↔ ∀ n, Continuous (g ∘ toUnionOf S n) := by
  rw [(isQuotientMap_unionEval S).continuous_iff, continuous_sigma_iff]
  rfl

/-- Homotopies out of `X_∞` are compatible jointly continuous stage homotopies. -/
theorem continuous_union_homotopy_iff {Z : Type*} [TopologicalSpace Z] (H : Union S × I → Z) :
    Continuous H ↔ ∀ n, Continuous fun p : S n × I => H (toUnionOf S n p.1, p.2) := by
  constructor
  · exact fun hH n => hH.comp ((continuous_toUnionOf S n).prodMap continuous_id)
  · intro h
    have hq := isQuotientMap_prodMap_id (T := I) (isQuotientMap_unionEval S)
    rw [hq.continuous_iff]
    let e := Homeomorph.sigmaProdDistrib (ι := ℕ) (X := fun n => S n) (Y := I)
    have h2 : Continuous fun q : Σ n, S n × I => H (toUnionOf S q.1 q.2.1, q.2.2) :=
      continuous_sigma fun n => h n
    convert h2.comp e.continuous using 1
    funext ⟨⟨n, p⟩, t⟩
    rfl

section ClosedInclusions

variable {S} (hS : Monotone S)

/-- The inclusion `Xₘ → Xₘ'` for `m ≤ m'`. -/
def inclLe {m m' : ℕ} (h : m ≤ m') : S m → S m' := Set.inclusion (hS h)

include hS in
theorem isClosedEmbedding_inclLe (hemb : ∀ n, IsClosedEmbedding (Set.inclusion (hS (Nat.le_succ n))))
    {m m' : ℕ} (h : m ≤ m') : IsClosedEmbedding (inclLe hS h) := by
  induction m', h using Nat.le_induction with
  | base =>
    have : inclLe hS (le_refl m) = id := funext fun x => rfl
    rw [this]
    exact IsClosedEmbedding.id
  | succ k hk ih =>
    have : inclLe hS (hk.trans (Nat.le_succ k)) =
        Set.inclusion (hS (Nat.le_succ k)) ∘ inclLe hS hk := funext fun x => rfl
    rw [this]
    exact (hemb k).comp ih

/-- For a sequence of closed inclusions, each `Xₙ → X_∞` is a closed embedding. -/
theorem isClosedEmbedding_toUnionOf
    (hemb : ∀ n, IsClosedEmbedding (Set.inclusion (hS (Nat.le_succ n)))) (n : ℕ) :
    IsClosedEmbedding (toUnionOf S n) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_toUnionOf S n)
    (fun x y h => Subtype.ext (congrArg (fun z : Union S => (z.1 : Y)) h)) ?_
  intro C hC
  rw [isClosed_iSup_iff]
  intro m
  rw [isClosed_coinduced]
  rcases le_total n m with h | h
  · have : toUnionOf S m ⁻¹' (toUnionOf S n '' C) = inclLe hS h '' C := by
      ext x
      constructor
      · rintro ⟨c, hc, hcx⟩
        exact ⟨c, hc, Subtype.ext (congrArg (fun z : Union S => (z.1 : Y)) hcx)⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hc, rfl⟩
    rw [this]
    exact (isClosedEmbedding_inclLe hS hemb h).isClosedMap C hC
  · have : toUnionOf S m ⁻¹' (toUnionOf S n '' C) = inclLe hS h ⁻¹' C := by
      ext x
      constructor
      · rintro ⟨c, hc, hcx⟩
        have : c = inclLe hS h x := Subtype.ext (congrArg (fun z : Union S => (z.1 : Y)) hcx)
        rw [Set.mem_preimage, ← this]
        exact hc
      · intro hx
        exact ⟨_, hx, rfl⟩
    rw [this]
    exact hC.preimage (isClosedEmbedding_inclLe hS hemb h).continuous

end ClosedInclusions

end Union

end StableAdams.ArithmeticFractureSquare.Telescope
