module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Functor
public import Mathlib.Algebra.Group.End
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.EnrichedCategory
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.DegeneracyInvariance

@[expose] public section

/-!
# The flanked nondegenerate necklace normal form of `𝔖 K(x, y)`

A **normal word** from `x` to `y` is a list of beads `(τ_i ∈ K_{m_i + 1}, F_i)` with every `τ_i`
nondegenerate and every flag flanked (`F_i(0) = {0, m_i + 1}`, `F_i(q) = everything`), chaining
from `x` to `y` (`Chn`). Its realization `rz` is the composite of the bead letters in the level
category `𝔖 K_q`.

* `rep_all`: every `q`-simplex of `𝔖 K(x, y)` is the realization of a normal word (existence,
  proved with the generating relations only);
* `nfF_rz`: the normal-form functor recovers a normal word from its realization;
* **`normal_form_bijective` / `nfEquiv`**: the realization is a bijection from normal words onto
  `𝔖 K(x, y)_q` (Dugger–Spivak, *Rigidification of quasi-categories*, Cor. 4.8, in the retained
  inclusion-ordered model);
* `rz_append`: composition is concatenation; `rz_nil`: identities are empty words;
* `nf_face`: the normal form of a simplicial operator `φ^*` applied to a normal word is the
  concatenation of the normal forms of its beads with reindexed flags.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

universe u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

variable {K : SSet.{u}}

/-! ### Chains with prescribed vertex sets -/

/-- The chain of `T[n](a, b)` with prescribed vertex sets. -/
def mkCh {n q : ℕ} (a b : Fin (n + 1)) (S : Fin (q + 1) → Finset (Fin (n + 1))) (hS : Monotone S)
    (ha : ∀ i, a ∈ S i) (hb : ∀ i, b ∈ S i) (hle : ∀ i t, t ∈ S i → a ≤ t ∧ t ≤ b) :
    (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n a) (tO.{u} n b)).obj (op ⦋q⦌) :=
  (show ComposableArrows ((tO.{u} n a) ⟶ (tO.{u} n b)) q from
  { obj := fun i =>
      { I := {t | t.down ∈ S i}
        left := ha i
        right := hb i
        left_le := fun t ht => (hle i t.down ht).1
        le_right := fun t ht => (hle i t.down ht).2 }
    map := fun {i j} h => InducedCategory.homMk (homOfLE fun t ht => hS (leOfHom h) ht)
    map_id := fun _ => InducedCategory.hom_ext (Subsingleton.elim _ _)
    map_comp := fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _) })

lemma sv_mkCh {n q : ℕ} (a b : Fin (n + 1)) (S : Fin (q + 1) → Finset (Fin (n + 1)))
    (hS : Monotone S) (ha : ∀ i, a ∈ S i) (hb : ∀ i, b ∈ S i)
    (hle : ∀ i t, t ∈ S i → a ≤ t ∧ t ≤ b) (i : Fin (q + 1)) : sv (mkCh.{u} a b S hS ha hb hle) i = S i := by
  ext t
  rw [mem_sv]
  rfl

/-! ### Words and their realization -/

/-- The letter of a bead. -/
def NB.lt {q : ℕ} (b : NB K q) : Letter K q :=
  ⟨b.m + 1, b.τ, tO _ 0, tO _ (Fin.last _), ofFl b.F⟩

/-- The source vertex of a bead. -/
abbrev NB.src {q : ℕ} (b : NB K q) : K _⦋0⦌ := vtx K b.τ (tO _ 0)

/-- The target vertex of a bead. -/
abbrev NB.tgt {q : ℕ} (b : NB K q) : K _⦋0⦌ := vtx K b.τ (tO _ (Fin.last _))

/-- A word **chains** from `x` to `y`. -/
def Chn {q : ℕ} : K _⦋0⦌ → K _⦋0⦌ → List (NB K q) → Prop
  | x, y, [] => x = y
  | x, y, b :: l => b.src = x ∧ Chn b.tgt y l

lemma chn_append {q : ℕ} : ∀ (l₁ l₂ : List (NB K q)) {x y z : K _⦋0⦌},
    Chn x y l₁ → Chn y z l₂ → Chn x z (l₁ ++ l₂)
  | [], _, _, _, _, h₁, h₂ => h₁ ▸ h₂
  | _ :: l₁, l₂, _, _, _, h₁, h₂ => ⟨h₁.1, chn_append l₁ l₂ h₁.2 h₂⟩

/-- **The realization of a word** in the level category `𝔖 K_q`. -/
def rz {q : ℕ} : (l : List (NB K q)) → (x y : K _⦋0⦌) → Chn x y l → (mkO K q x ⟶ mkO K q y)
  | [], _, _, h => eqToHom (congrArg (mkO K q) h)
  | b :: l, x, y, h =>
      gen (⟨b.lt, h.1, rfl⟩ : @Quiver.Hom (Q K q) _ x b.tgt) ≫ rz l b.tgt y h.2

lemma rz_nil {q : ℕ} (x : K _⦋0⦌) : rz ([] : List (NB K q)) x x rfl = 𝟙 _ := rfl

/-- **Composition is concatenation.** -/
theorem rz_append {q : ℕ} : ∀ (l₁ l₂ : List (NB K q)) {x y z : K _⦋0⦌} (h₁ : Chn x y l₁)
    (h₂ : Chn y z l₂), rz (l₁ ++ l₂) x z (chn_append l₁ l₂ h₁ h₂) = rz l₁ x y h₁ ≫ rz l₂ y z h₂
  | [], l₂, x, y, z, h₁, h₂ => by
    subst h₁
    change rz l₂ x z _ = eqToHom rfl ≫ rz l₂ x z h₂
    rw [eqToHom_refl, Category.id_comp]
  | b :: l₁, l₂, x, y, z, h₁, h₂ => by
    change _ ≫ rz (l₁ ++ l₂) b.tgt z _ = (_ ≫ rz l₁ b.tgt y h₁.2) ≫ rz l₂ y z h₂
    rw [rz_append l₁ l₂ h₁.2 h₂, Category.assoc]

/-! ### The normal form of letters from `0` to `n` -/

lemma normL_full {q n : ℕ} (σ : K _⦋n⦌)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n 0) (tO.{u} n (Fin.last n))).obj (op ⦋q⦌)) :
    normL (⟨n, σ, tO n 0, tO n (Fin.last n), p⟩ : Letter K q) = normB n σ (toFl p) := by
  unfold normL
  have hD : lD (⟨n, σ, tO n 0, tO n (Fin.last n), p⟩ : Letter K q) = n := by
    simp [lD]
  exact normB_restrict σ (toFl p) (lI (⟨n, σ, tO n 0, tO n (Fin.last n), p⟩ : Letter K q))
    (fun s _ => ⟨⟨s.val, by have := s.isLt; change s.val < lD _ + 1; omega⟩,
      Fin.ext (by rw [lI_val]; simp)⟩)
    ((mem_lF _ 0 0).1 (lF (⟨n, σ, tO n 0, tO n (Fin.last n), p⟩ : Letter K q)).h0 :)
    ((mem_lF _ 0 _).1 (lF (⟨n, σ, tO n 0, tO n (Fin.last n), p⟩ : Letter K q)).hl :)

/-- The normal form of a normal bead letter is the bead. -/
lemma normL_bead {q : ℕ} (b : NB K q) (hb : b.Normal) : normL b.lt = [b] := by
  unfold NB.lt
  rw [normL_full, toFl_ofFl, normB_normal b hb]

lemma nfF_gen' {q : ℕ} {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K q) _ x y) :
    (nfF q).map (gen e) = normL e.1 := nfF_gen e

/-- **The normal-form functor recovers a normal word from its realization.** -/
theorem nfF_rz {q : ℕ} : ∀ (l : List (NB K q)) (x y : K _⦋0⦌) (h : Chn x y l),
    (∀ b ∈ l, b.Normal) → (nfF q).map (rz l x y h) = l
  | [], x, y, h, _ => by
    subst h
    change (nfF q).map (𝟙 _) = []
    rw [CategoryTheory.Functor.map_id]
    rfl
  | b :: l, x, y, h, hn => by
    change (nfF q).map (_ ≫ _) = _
    rw [CategoryTheory.Functor.map_comp, nfF_gen', nfF_rz l _ y h.2 (fun b' hb' => hn b' (List.mem_cons_of_mem _ hb')),
      normL_bead b (hn b List.mem_cons_self)]
    rfl

/-! ### Every simplex is represented -/

/-- `f` is the realization of a normal word. -/
def Rep {q : ℕ} {x y : K _⦋0⦌} (f : mkO K q x ⟶ mkO K q y) : Prop :=
  ∃ (l : List (NB K q)) (h : Chn x y l), (∀ b ∈ l, b.Normal) ∧ rz l x y h = f

lemma gen_eqToHom {q : ℕ} {x y y' : K _⦋0⦌} (l : Letter K q) (h : l.src = x ∧ l.tgt = y)
    (e : y = y') :
    gen (⟨l, h⟩ : @Quiver.Hom (Q K q) _ x y) ≫ eqToHom (congrArg (mkO K q) e) =
      gen (⟨l, h.1, h.2.trans e⟩ : @Quiver.Hom (Q K q) _ x y') := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

lemma rep_id {q : ℕ} (x : K _⦋0⦌) : Rep (𝟙 (mkO K q x)) :=
  ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩

lemma rep_comp {q : ℕ} {x y z : K _⦋0⦌} {f : mkO K q x ⟶ mkO K q y} {g : mkO K q y ⟶ mkO K q z}
    (hf : Rep f) (hg : Rep g) : Rep (f ≫ g) := by
  obtain ⟨l₁, h₁, n₁, rfl⟩ := hf
  obtain ⟨l₂, h₂, n₂, rfl⟩ := hg
  refine ⟨l₁ ++ l₂, chn_append l₁ l₂ h₁ h₂, fun b hb => ?_, rz_append l₁ l₂ h₁ h₂⟩
  rcases List.mem_append.1 hb with h | h
  · exact n₁ b h
  · exact n₂ b h

lemma rep_eq {q : ℕ} {x y : K _⦋0⦌} {f g : mkO K q x ⟶ mkO K q y} (h : f = g) (hf : Rep f) : Rep g :=
  h ▸ hf

/-- Letters with equal data give equal generators. -/
lemma gen_eq_of_sv {q n : ℕ} {σ : K _⦋n⦌} {a b a' b' : T.{u} n}
    {p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)}
    {p' : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj (op ⦋q⦌)} (ha : a = a') (hb : b = b')
    (hp : ∀ i, sv p i = sv p' i) {x y : K _⦋0⦌} (h h') :
    gen (⟨⟨n, σ, a, b, p⟩, h⟩ : @Quiver.Hom (Q K q) _ x y) =
      gen (⟨⟨n, σ, a', b', p'⟩, h'⟩ : @Quiver.Hom (Q K q) _ x y) := by
  subst ha hb
  obtain rfl := chain_ext hp
  rfl

/-- The reindexing relation in generator form. -/
lemma gen_reidx {q n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) {x y : K _⦋0⦌} (h1 h2) :
    gen (⟨⟨n, K.map θ.op σ, a, b, p⟩, h1⟩ : @Quiver.Hom (Q K q) _ x y) =
      gen (⟨⟨n', σ, (tf θ).obj a, (tf θ).obj b, ((tf θ).map a b).app _ p⟩, h2⟩ :
        @Quiver.Hom (Q K q) _ x y) :=
  CategoryTheory.Quotient.sound _ (R.reidx θ σ a b p h1 h2)

/-- The composition relation in generator form. -/
lemma gen_comp {q n : ℕ} (σ : K _⦋n⦌) (a b c : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (p' : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋q⦌)) {x y z : K _⦋0⦌}
    (hx : vtx K σ a = x) (hy : vtx K σ b = y) (hz : vtx K σ c = z) :
    gen (⟨⟨n, σ, a, b, p⟩, hx, hy⟩ : @Quiver.Hom (Q K q) _ x y) ≫
        gen (⟨⟨n, σ, b, c, p'⟩, hy, hz⟩ : @Quiver.Hom (Q K q) _ y z) =
      gen (⟨⟨n, σ, a, c, lcomp q p p'⟩, hx, hz⟩ : @Quiver.Hom (Q K q) _ x z) :=
  ((Quotient.functor _).map_comp _ _).symm.trans
    (CategoryTheory.Quotient.sound _ (R.comp σ a b c p p' hx hy hz))

lemma tf_obj {n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (i : Fin (n + 1)) :
    (tf θ).obj (tO.{u} n i) = tO.{u} n' (θ.toOrderHom i) := rfl

lemma tO_eq {n : ℕ} {i j : Fin (n + 1)} (h : i.val = j.val) : tO.{u} n i = tO.{u} n j := by
  rw [Fin.ext h]

/-- A letter on a vertex is an identity. -/
lemma gen_point {q : ℕ} (τ : K _⦋0⦌) (a b : T.{u} 0)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) {x y : K _⦋0⦌}
    (h : vtx K τ a = x ∧ vtx K τ b = y) :
    ∃ hxy : x = y, gen (⟨⟨0, τ, a, b, p⟩, h⟩ : @Quiver.Hom (Q K q) _ x y) =
      eqToHom (congrArg (mkO K q) hxy) := by
  have hab : a = b := by
    obtain ⟨⟨a⟩⟩ := a; obtain ⟨⟨b⟩⟩ := b
    rw [show a = b from Fin.ext (by have := a.isLt; have := b.isLt; omega)]
  subst hab
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl]
  refine (gen_eq_of_sv (p' := lid q a) rfl rfl (fun i => ?_) _ ⟨rfl, rfl⟩).trans
    (CategoryTheory.Quotient.sound _ (R.ident τ a rfl))
  rw [sv_lid]
  ext t
  rw [Finset.mem_singleton]
  constructor
  · intro; exact Fin.ext (by have := t.isLt; have := a.as.down.isLt; omega)
  · rintro rfl; exact a_mem_sv p i

/-- **Every flagged simplex letter from `0` to `n` is represented by a normal word.** -/
theorem rep_bead {q : ℕ} (n : ℕ) (σ : K _⦋n⦌) (F : Fl n q) (x y : K _⦋0⦌)
    (hx : vtx K σ (tO n 0) = x) (hy : vtx K σ (tO n (Fin.last n)) = y) :
    Rep (gen (⟨⟨n, σ, tO n 0, tO n (Fin.last n), ofFl F⟩, hx, hy⟩ : @Quiver.Hom (Q K q) _ x y)) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
  by_cases hU : F.top = Finset.univ
  · by_cases hJ : F.intJ.Nonempty
    · -- split at the first interior joint
      obtain ⟨hj, hj0, hjn⟩ := F.jn_spec hJ
      set j := F.jn hJ with hjdef
      classical
      let S₁ : Fin (q + 1) → Finset (Fin (n + 1)) := fun i => (F.S i).filter fun t => t ≤ j
      let S₂ : Fin (q + 1) → Finset (Fin (n + 1)) := fun i => (F.S i).filter fun t => j ≤ t
      have hjS : ∀ i, j ∈ F.S i := fun i => F.mono (Fin.zero_le i) hj
      have hS₁ : Monotone S₁ := fun i i' hii' => Finset.filter_subset_filter _ (F.mono hii')
      have hS₂ : Monotone S₂ := fun i i' hii' => Finset.filter_subset_filter _ (F.mono hii')
      obtain ⟨p₁, hp₁⟩ : ∃ p₁ : (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n 0) (tO.{u} n j)).obj
          (op ⦋q⦌), ∀ i, sv p₁ i = S₁ i :=
        ⟨mkCh.{u} 0 j S₁ hS₁ (fun i => Finset.mem_filter.2 ⟨F.zero_mem i, Fin.zero_le _⟩)
          (fun i => Finset.mem_filter.2 ⟨hjS i, le_rfl⟩)
          (fun i t ht => ⟨Fin.zero_le _, (Finset.mem_filter.1 ht).2⟩), sv_mkCh _ _ _ _ _ _ _⟩
      obtain ⟨p₂, hp₂⟩ : ∃ p₂ : (EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} n j)
          (tO.{u} n (Fin.last n))).obj (op ⦋q⦌), ∀ i, sv p₂ i = S₂ i :=
        ⟨mkCh.{u} j (Fin.last n) S₂ hS₂ (fun i => Finset.mem_filter.2 ⟨hjS i, le_rfl⟩)
          (fun i => Finset.mem_filter.2 ⟨F.last_mem i, Fin.le_last _⟩)
          (fun i t ht => ⟨(Finset.mem_filter.1 ht).2, Fin.le_last _⟩), sv_mkCh _ _ _ _ _ _ _⟩
      have hsplit : gen (⟨⟨n, σ, tO n 0, tO n (Fin.last n), ofFl F⟩, hx, hy⟩ :
            @Quiver.Hom (Q K q) _ x y) =
          gen (⟨⟨n, σ, tO n 0, tO n j, p₁⟩, hx, rfl⟩ : @Quiver.Hom (Q K q) _ x (vtx K σ (tO n j))) ≫
          gen (⟨⟨n, σ, tO n j, tO n (Fin.last n), p₂⟩, rfl, hy⟩ :
            @Quiver.Hom (Q K q) _ (vtx K σ (tO n j)) y) := by
        rw [gen_comp σ _ _ _ p₁ p₂ hx rfl hy]
        refine gen_eq_of_sv rfl rfl (fun i => ?_) _ _
        rw [sv_ofFl, sv_lcomp, hp₁, hp₂]
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
        constructor
        · intro ht; rcases le_total t j with h | h
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr ⟨ht, h⟩
        · rintro (⟨ht, -⟩ | ⟨ht, -⟩) <;> exact ht
      rw [hsplit]
      refine rep_comp ?_ ?_
      · -- the left part
        have hv1 : vtx K (K.map (ivl 0 j.val n (by omega)).op σ) (tO j.val 0) = x := by
          rw [vtx_map, tf_obj, ← hx]; first | (congr 1; done) | (congr 1; exact tO_eq (by simp))
        have hv2 : vtx K (K.map (ivl 0 j.val n (by omega)).op σ) (tO j.val (Fin.last _)) =
            vtx K σ (tO n j) := by
          rw [vtx_map, tf_obj]; first | (congr 1; done) | (congr 1; exact tO_eq (by simp))
        refine rep_eq ?_ (ih j.val hjn _ (F.lp j hj) x _ hv1 hv2)
        rw [gen_reidx _ _ _ _ _ _ ⟨(vtx_map _ _ _).symm.trans hv1, (vtx_map _ _ _).symm.trans hv2⟩]
        refine gen_eq_of_sv (tO_eq (by simp)) (tO_eq (by simp)) (fun i => ?_) _ _
        refine (sv_tf _ _ i).trans ?_
        rw [sv_ofFl, hp₁]
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, S₁]
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [Fl.mem_lp] at hs
          refine ⟨memv (by simp) hs, Fin.le_iff_val_le_val.2 ?_⟩
          simp only [ivl_val]; have := s.isLt; omega
        · rintro ⟨ht, htj⟩
          have := Fin.le_iff_val_le_val.1 htj
          exact ⟨⟨t.val, by omega⟩, (Fl.mem_lp _ _ _ _ _).2 (memv rfl ht), Fin.ext (by simp)⟩
      · -- the right part
        have hv1 : vtx K (K.map (ivl j.val (n - j.val) n (by omega)).op σ) (tO (n - j.val) 0) =
            vtx K σ (tO n j) := by
          rw [vtx_map, tf_obj]; first | (congr 1; done) | (congr 1; exact tO_eq (by simp))
        have hv2 : vtx K (K.map (ivl j.val (n - j.val) n (by omega)).op σ)
            (tO (n - j.val) (Fin.last _)) = y := by
          rw [vtx_map, tf_obj, ← hy]; first | (congr 1; done) | (congr 1; exact tO_eq (by simp; omega))
        refine rep_eq ?_ (ih (n - j.val) (by omega) _ (F.rp j (n - j.val) (by omega) hj) _ y hv1 hv2)
        rw [gen_reidx _ _ _ _ _ _ ⟨(vtx_map _ _ _).symm.trans hv1, (vtx_map _ _ _).symm.trans hv2⟩]
        refine gen_eq_of_sv (tO_eq (by simp)) (tO_eq (by simp; omega)) (fun i => ?_) _ _
        refine (sv_tf _ _ i).trans ?_
        rw [sv_ofFl, hp₂]
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, S₂]
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [Fl.mem_rp] at hs
          refine ⟨memv (by simp) hs, Fin.le_iff_val_le_val.2 ?_⟩
          simp only [ivl_val]; omega
        · rintro ⟨ht, htj⟩
          have := Fin.le_iff_val_le_val.1 htj
          have := t.isLt
          exact ⟨⟨t.val - j.val, by omega⟩, (Fl.mem_rp _ _ _ _ _ _ _).2 (memv (by simp; omega) ht),
            Fin.ext (by simp; omega)⟩
    · -- a flanked single bead: Eilenberg–Zilber
      obtain ⟨m, s, hs, τ, rfl⟩ := K.exists_nonDegenerate σ
      rw [gen_reidx s τ.1 _ _ _ _ ⟨(vtx_map s τ.1 _).symm.trans hx, (vtx_map s τ.1 _).symm.trans hy⟩]
      have hbot : F.bot = {0, Fin.last n} := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ht
          by_contra hne
          push Not at hne
          refine hJ ⟨t, (F.mem_intJ t).2 ⟨ht, ?_, ?_⟩⟩
          · exact Nat.pos_of_ne_zero fun h => hne.1 (Fin.ext h)
          · exact lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) fun h => hne.2 (Fin.ext h)
        · rintro (rfl | rfl)
          · exact F.h0
          · exact F.hl
      cases m with
      | zero =>
        obtain ⟨hxy, hg⟩ := gen_point τ.1 _ _ (((tf s).map (tO n 0) (tO n (Fin.last n))).app _ (ofFl F))
          ⟨(vtx_map s τ.1 _).symm.trans hx, (vtx_map s τ.1 _).symm.trans hy⟩
        subst hxy
        rw [hg, eqToHom_refl]
        exact rep_id _
      | succ m' =>
        refine ⟨[⟨m', τ.1, F.push s (epi_zero s) (epi_last s)⟩], ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [← hx, vtx_map, tf_obj, epi_zero]
        · change vtx K τ.1 (tO _ (Fin.last _)) = y
          rw [← hy, vtx_map, tf_obj, epi_last]
        · intro b hb
          rw [List.mem_singleton] at hb
          subst hb
          refine ⟨τ.2, ?_, ?_⟩
          · change (F.push s (epi_zero s) (epi_last s)).S 0 = _
            rw [Fl.push_S]
            change F.bot.image _ = _
            rw [hbot, Finset.image_insert, Finset.image_singleton, epi_zero, epi_last]
          · change (F.push s (epi_zero s) (epi_last s)).top = _
            rw [top_push, hU]
            ext t
            simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
            exact surj_of_epi s t
        · simp only [rz]
          rw [gen_eqToHom _ _ (by
            change vtx K τ.1 (tO _ (Fin.last _)) = y; rw [← hy, vtx_map, tf_obj, epi_last])]
          refine gen_eq_of_sv (by rw [tf_obj, epi_zero] : tO (m' + 1) 0 = (tf s).obj (tO n 0))
            (by rw [tf_obj, epi_last] : tO (m' + 1) (Fin.last _) = (tf s).obj (tO n (Fin.last n)))
            (fun i => ?_) _ _
          rw [sv_ofFl, sv_tf, sv_ofFl, Fl.push_S]
  · -- restrict to the top set
    have h1 : F.top.card < (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := F.top_ne.card_pos
    have hv1 : vtx K (K.map F.eU.op σ) (tO _ 0) = x := by
      rw [vtx_map, tf_obj, Fl.eU_zero, hx]
    have hv2 : vtx K (K.map F.eU.op σ) (tO _ (Fin.last _)) = y := by
      rw [vtx_map, tf_obj, Fl.eU_last, hy]
    refine rep_eq ?_ (ih (F.top.card - 1) (by omega) _ F.restr x y hv1 hv2)
    rw [gen_reidx _ _ _ _ _ _ ⟨(vtx_map _ _ _).symm.trans hv1, (vtx_map _ _ _).symm.trans hv2⟩]
    refine gen_eq_of_sv (by rw [tf_obj, Fl.eU_zero]) (by rw [tf_obj, Fl.eU_last]) (fun i => ?_) _ _
    refine (sv_tf _ _ i).trans ?_
    rw [sv_ofFl, sv_ofFl]
    ext t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [restr_eq, Fl.mem_pull] at hs
      exact hs
    · intro ht
      obtain ⟨s, hs⟩ : ∃ s : Fin (F.top.card - 1 + 1), F.eU.toOrderHom s = t :=
        mem_range_embU F.top F.top_ne (F.S_le_top i ht)
      refine ⟨s, ?_, hs⟩
      rw [restr_eq, Fl.mem_pull, hs]
      exact ht

/-- **Every generator is represented by a normal word.** -/
theorem rep_gen {q : ℕ} {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K q) _ x y) : Rep (gen e) := by
  obtain ⟨⟨n, σ, a, b, p⟩, hx, hy⟩ := e
  have hab := ab_val p
  have hD : lD (⟨n, σ, a, b, p⟩ : Letter K q) = b.as.down.val - a.as.down.val := rfl
  have hlv : ∀ t, ((lI (⟨n, σ, a, b, p⟩ : Letter K q)).toOrderHom t).val = a.as.down.val + t.val :=
    fun t => rfl
  have e0 : tO n ((lI (⟨n, σ, a, b, p⟩ : Letter K q)).toOrderHom 0) = a :=
    tO_eq (by rw [hlv]; rfl)
  have el : tO n ((lI (⟨n, σ, a, b, p⟩ : Letter K q)).toOrderHom (Fin.last _)) = b :=
    tO_eq (by
      rw [hlv]
      change a.as.down.val + lD (⟨n, σ, a, b, p⟩ : Letter K q) = b.as.down.val
      rw [hD]; omega)
  have hv1 : vtx K (K.map (lI (⟨n, σ, a, b, p⟩ : Letter K q)).op σ) (tO _ 0) = x := by
    rw [vtx_map, tf_obj, e0]; exact hx
  have hv2 : vtx K (K.map (lI (⟨n, σ, a, b, p⟩ : Letter K q)).op σ) (tO _ (Fin.last _)) = y := by
    rw [vtx_map, tf_obj, el]; exact hy
  refine rep_eq ?_ (rep_bead _ _ (lF (⟨n, σ, a, b, p⟩ : Letter K q)) x y hv1 hv2)
  rw [gen_reidx _ _ _ _ _ _ ⟨(vtx_map _ _ _).symm.trans hv1, (vtx_map _ _ _).symm.trans hv2⟩]
  refine gen_eq_of_sv e0 el (fun i => ?_) _ _
  refine (sv_tf _ _ i).trans ?_
  rw [sv_ofFl]
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (mem_lF _ i s).1 hs
  · intro ht
    have h1 := le_of_mem_sv p ht
    have ha := Fin.le_iff_val_le_val.1 h1.1
    have hb := Fin.le_iff_val_le_val.1 h1.2
    have hlt : t.val - a.as.down.val < lD (⟨n, σ, a, b, p⟩ : Letter K q) + 1 := by rw [hD]; omega
    refine ⟨⟨t.val - a.as.down.val, hlt⟩, (mem_lF _ i _).2 (memv ?_ ht), Fin.ext ?_⟩
    · rw [hlv]; simp only; omega
    · rw [hlv]; simp only; omega

/-- **Every `q`-simplex of `𝔖 K(x, y)` is the realization of a normal word.** -/
theorem rep_all {q : ℕ} {x y : K _⦋0⦌} (f : mkO K q x ⟶ mkO K q y) : Rep f := by
  exact C.induction (K := K) (m := q) (fun {X Y} g => @Rep K q X.as Y.as g)
    (fun x => rep_id (K := K) (q := q) x)
    (fun {x y z} g e hg => rep_comp hg (rep_gen (K := K) (q := q) (x := y) (y := z) e)) f

/-! ### The normal-form theorem -/

/-- The normal words from `x` to `y` of degree `q`. -/
def NWord (q : ℕ) (x y : K _⦋0⦌) : Type u :=
  {l : List (NB K q) // (∀ b ∈ l, b.Normal) ∧ Chn x y l}

/-- **The flanked nondegenerate normal form** (Dugger–Spivak, Cor. 4.8): the realization of normal
words is a bijection onto the `q`-simplices of `𝔖 K(x, y)`. -/
theorem normal_form_bijective (q : ℕ) (x y : K _⦋0⦌) :
    Function.Bijective (fun l : NWord (K := K) q x y => rz l.1 x y l.2.2) := by
  refine ⟨fun l₁ l₂ h => Subtype.ext ?_, fun f => ?_⟩
  · have := congrArg (fun f => (nfF q).map f) h
    simp only at this
    rwa [nfF_rz _ _ _ _ l₁.2.1, nfF_rz _ _ _ _ l₂.2.1] at this
  · obtain ⟨l, h, hn, rfl⟩ := rep_all f
    exact ⟨⟨l, hn, h⟩, rfl⟩

/-- **The normal-form equivalence** `NWord q x y ≃ 𝔖 K(x, y)_q`. -/
noncomputable def nfEquiv (q : ℕ) (x y : K _⦋0⦌) :
    NWord (K := K) q x y ≃
      (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj (op ⦋q⦌) :=
  Equiv.ofBijective _ (normal_form_bijective q x y)

lemma nfEquiv_apply (q : ℕ) (x y : K _⦋0⦌) (l : NWord (K := K) q x y) :
    nfEquiv q x y l = rz l.1 x y l.2.2 := rfl

/-- The inverse of the normal-form equivalence is the normal-form functor. -/
lemma nfEquiv_symm (q : ℕ) (x y : K _⦋0⦌)
    (f : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj (op ⦋q⦌)) :
    ((nfEquiv q x y).symm f).1 = (nfF q).map (X := mkO K q x) (Y := mkO K q y) f := by
  conv_rhs => rw [← (nfEquiv q x y).apply_symm_apply f]
  rw [nfEquiv_apply, nfF_rz _ _ _ _ ((nfEquiv q x y).symm f).2.1]

/-! ### Simplicial operators -/

lemma opF_gen' {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K q) _ x y) :
    (opF φ).map (gen e) = gen (⟨Letter.map φ e.1, e.2⟩ : @Quiver.Hom (Q K k) _ x y) :=
  opF_gen φ e

/-- The flag reindexed along an ordinal map of degrees. -/
def Fl.reidx {n q k : ℕ} (F : Fl n q) (φ : ⦋k⦌ ⟶ ⦋q⦌) : Fl n k where
  S i := F.S (φ.toOrderHom i)
  mono i j hij := F.mono (φ.toOrderHom.monotone hij)
  h0 := F.zero_mem _
  hl := F.last_mem _

lemma sv_map {n q k : ℕ} {a b : T.{u} n} (φ : ⦋k⦌ ⟶ ⦋q⦌)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (i : Fin (k + 1)) :
    sv ((EnrichedCategory.Hom (V := SSet.{u}) a b).map φ.op p) i = sv p (φ.toOrderHom i) := by
  ext t
  rw [mem_sv, mem_sv]
  rfl

/-- **Faces and degeneracies of normal words**: the normal form of `φ^*` of a realized normal word
is the concatenation of the normal forms of its beads with reindexed flags. -/
theorem nf_face {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) : ∀ (l : List (NB K q)) (x y : K _⦋0⦌) (h : Chn x y l),
    (nfF k).map ((opF φ).map (rz l x y h)) =
      l.flatMap fun b => normB (b.m + 1) b.τ (b.F.reidx φ)
  | [], x, y, h => by
    subst h
    change (nfF k).map ((opF φ).map (𝟙 _)) = []
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  | b :: l, x, y, h => by
    have h1 : (nfF k).map ((opF φ).map (gen (⟨b.lt, h.1, rfl⟩ : @Quiver.Hom (Q K q) _ x b.tgt))) =
        normB (b.m + 1) b.τ (b.F.reidx φ) := by
      refine (congrArg (fun f => (nfF k).map f) (opF_gen' φ _)).trans ((nfF_gen' _).trans ?_)
      refine (normL_full (q := k) b.τ ((EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} (b.m + 1) 0)
        (tO.{u} (b.m + 1) (Fin.last _))).map φ.op (ofFl b.F))).trans ?_
      congr 1
      ext i t
      change t ∈ sv _ i ↔ _
      rw [sv_map, sv_ofFl]
      rfl
    change (nfF k).map ((opF φ).map (_ ≫ _)) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, List.flatMap_cons]
    exact congrArg₂ (fun u v => List.append u v) h1 (nf_face φ l _ y h.2)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
