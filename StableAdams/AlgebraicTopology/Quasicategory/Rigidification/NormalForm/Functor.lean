module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.FlaggedSimplex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.DegeneracyInvariance
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Splitting

@[expose] public section

/-!
# The normal-form functor on the level categories of `𝔖 K`

For a letter `(σ, a, b, p)` of degree `q`, `normL` is the normal form of the flagged interval face
`(σ|[a, b], p)`. It respects the three generating relations of `𝔖 K_q` (identity, union
composition, reindexing along every ordinal map), so it defines a functor

  `nfF : 𝔖 K_q ⥤ NW K q`

into the category `NW K q` on the vertices of `K` whose morphisms are words (lists) of beads,
with concatenation as composition. This is the invariant proving uniqueness of normal forms.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

universe u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

variable {K : SSet.{u}}

lemma ab_val {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) :
    a.as.down.val ≤ b.as.down.val := Fin.le_iff_val_le_val.1 (ab_le p)

lemma normB_congr' {d q : ℕ} {σ σ' : K _⦋d⦌} {F F' : Fl d q} (hσ : σ = σ') (hF : F = F') :
    normB d σ F = normB d σ' F' := by subst hσ hF; rfl

/-- The interval length `b - a` of a letter. -/
def lD {q : ℕ} (l : Letter K q) : ℕ := l.b.as.down.val - l.a.as.down.val

lemma lD_le {q : ℕ} (l : Letter K q) : l.a.as.down.val + lD l ≤ l.n := by
  have := ab_val l.p; have := l.b.as.down.isLt; unfold lD; omega

/-- The interval face map `⦋b - a⦌ ⟶ ⦋n⦌` of a letter. -/
def lI {q : ℕ} (l : Letter K q) : ⦋lD l⦌ ⟶ ⦋l.n⦌ := ivl l.a.as.down.val (lD l) l.n (lD_le l)

lemma lI_val {q : ℕ} (l : Letter K q) (t : Fin (lD l + 1)) :
    ((lI l).toOrderHom t).val = l.a.as.down.val + t.val := rfl

instance lI_mono {q : ℕ} (l : Letter K q) : Mono (lI l) := by unfold lI; infer_instance

/-- `omega` after unfolding interval values and structure projections. -/
macro "wo" : tactic => `(tactic| first
  | omega
  | (simp only [lD, lI_val, Fin.val_zero, Fin.val_last, ivl_val, comp_apply'] at * <;> omega)
  | (dsimp only at * <;> omega))

/-- The flag of a letter on its interval. -/
noncomputable def lF {q : ℕ} (l : Letter K q) : Fl (lD l) q :=
  Fl.pullR (lI l) (sv l.p) (sv_mono l.p)
    (memv (by rw [lI_val, Fin.val_zero, Nat.add_zero]) (a_mem_sv l.p 0))
    (memv (by rw [lI_val]; have := ab_val l.p; simp only [Fin.val_last]; unfold lD; wo)
      (b_mem_sv l.p 0))

lemma mem_lF {q : ℕ} (l : Letter K q) (i : Fin (q + 1)) (t : Fin (lD l + 1)) :
    t ∈ (lF l).S i ↔ (lI l).toOrderHom t ∈ sv l.p i := Fl.mem_pullR _ _ _ _ _ _ _

/-- **The normal form of a letter**: the normal form of its flagged interval face. -/
noncomputable def normL {q : ℕ} (l : Letter K q) : List (NB K q) :=
  normB (lD l) (K.map (lI l).op l.σ) (lF l)

/-! ### The three relations -/

lemma normL_ident {q n : ℕ} (σ : K _⦋n⦌) (a : T.{u} n) :
    normL (⟨n, σ, a, a, lid q a⟩ : Letter K q) = [] :=
  normB_dim0 (by simp [lD]) _ _

/-- The flag on `[n]` of a chain from `a` to `b`, with the end vertices `0, n` added. -/
noncomputable def Fl.ofCh {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) : Fl n q := by
  classical
  exact
  { S := fun i => sv p i ∪ {0, Fin.last n}
    mono := fun i j hij => Finset.union_subset_union (sv_mono p hij) le_rfl
    h0 := by simp
    hl := by simp }

lemma mem_ofCh {n q : ℕ} {a b : T.{u} n}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) (i : Fin (q + 1)) (t : Fin (n + 1)) :
    t ∈ (Fl.ofCh p).S i ↔ t ∈ sv p i ∨ t = 0 ∨ t = Fin.last n := by
  classical
  unfold Fl.ofCh
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

lemma lI_mem_ofCh {q : ℕ} (l : Letter K q) (i : Fin (q + 1)) (t : Fin (lD l + 1)) :
    (lI l).toOrderHom t ∈ (Fl.ofCh l.p).S i ↔ (lI l).toOrderHom t ∈ sv l.p i := by
  rw [mem_ofCh]
  have ht : t.val ≤ lD l := Nat.le_of_lt_succ t.isLt
  have hab := ab_val l.p
  have hb := l.b.as.down.isLt
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h | h
  · exact h
  · have := congrArg Fin.val h
    rw [lI_val] at this
    exact memv (by rw [lI_val]; simp only [Fin.val_zero] at this; unfold lD at ht; wo)
      (a_mem_sv l.p i)
  · have := congrArg Fin.val h
    rw [lI_val, Fin.val_last] at this
    exact memv (by rw [lI_val]; unfold lD at ht; wo) (b_mem_sv l.p i)

lemma lF_eq {q : ℕ} (l : Letter K q) :
    lF l = (Fl.ofCh l.p).pull (lI l) ((lI_mem_ofCh l 0 0).2 ((mem_lF l 0 0).1 (lF l).h0))
      ((lI_mem_ofCh l 0 _).2 ((mem_lF l 0 _).1 (lF l).hl)) := by
  ext i t
  rw [Fl.mem_pull, lI_mem_ofCh, mem_lF]

lemma pull_eq_of_eq {n r q : ℕ} {F F' : Fl n q} (h : F = F') (e : ⦋r⦌ ⟶ ⦋n⦌) (h0 hl h0' hl') :
    F.pull e h0 hl = F'.pull e h0' hl' := by subst h; rfl

lemma normL_comp {q n : ℕ} (σ : K _⦋n⦌) (a b c : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌))
    (p' : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj (op ⦋q⦌)) :
    normL (⟨n, σ, a, c, lcomp q p p'⟩ : Letter K q) =
      normL (⟨n, σ, a, b, p⟩ : Letter K q) ++ normL (⟨n, σ, b, c, p'⟩ : Letter K q) := by
  have hab := ab_val p
  have hbc := ab_val p'
  have hc := c.as.down.isLt
  have hD : lD (⟨n, σ, a, c, lcomp q p p'⟩ : Letter K q) = c.as.down.val - a.as.down.val := rfl
  have hv : ∀ t, ((lI (⟨n, σ, a, c, lcomp q p p'⟩ : Letter K q)).toOrderHom t).val =
      a.as.down.val + t.val := fun t => rfl
  have hjlt : b.as.down.val - a.as.down.val < lD (⟨n, σ, a, c, lcomp q p p'⟩ : Letter K q) + 1 := by
    rw [hD]; wo
  have hj : (⟨b.as.down.val - a.as.down.val, hjlt⟩ : Fin (lD (⟨n, σ, a, c, lcomp q p p'⟩ :
      Letter K q) + 1)) ∈ (lF (⟨n, σ, a, c, lcomp q p p'⟩ : Letter K q)).bot := by
    rw [mem_lF]
    refine memv (?_ : _ = (b.as.down).val) ?_
    · rw [hv]; simp only; wo
    · rw [sv_lcomp]; exact Finset.mem_union_right _ (a_mem_sv p' 0)
  have hk : b.as.down.val - a.as.down.val + (c.as.down.val - b.as.down.val) =
      lD (⟨n, σ, a, c, lcomp q p p'⟩ : Letter K q) := by
    rw [hD]; wo
  -- the common flag on `[n]`
  set G := Fl.ofCh (lcomp q p p') with hG
  have hG₁ : Fl.ofCh p = G ∨ True := Or.inr trivial
  clear hG₁
  -- pieces: the face flags agree with those of `G`
  have e₁ : lF (⟨n, σ, a, b, p⟩ : Letter K q) = G.pull (lI (⟨n, σ, a, b, p⟩ : Letter K q))
      (by rw [mem_ofCh]; left; rw [sv_lcomp, Finset.mem_union]; left; exact memv (by rw [lI_val, Fin.val_zero, Nat.add_zero]) (a_mem_sv p 0))
      (by rw [mem_ofCh]; left; rw [sv_lcomp, Finset.mem_union]; left
          exact memv (by rw [lI_val]; simp only [Fin.val_last, lD]; wo) (b_mem_sv p 0)) := by
    ext i t
    have ht : t.val ≤ b.as.down.val - a.as.down.val := Nat.le_of_lt_succ t.isLt
    rw [mem_lF, Fl.mem_pull, mem_ofCh, sv_lcomp, Finset.mem_union]
    constructor
    · intro h; exact Or.inl (Or.inl h)
    · rintro ((h | h) | h | h)
      · exact h
      · have h1 := Fin.le_iff_val_le_val.1 (le_of_mem_sv p' h).1
        rw [lI_val] at h1
        exact memv (by rw [lI_val]; simp only at h1 ⊢; wo) (b_mem_sv p i)
      · have := congrArg Fin.val h; rw [lI_val] at this
        exact memv (by rw [lI_val]; simp only [Fin.val_zero] at this; wo) (a_mem_sv p i)
      · have := congrArg Fin.val h; rw [lI_val, Fin.val_last] at this
        exact memv (by rw [lI_val]; simp only at this ⊢; wo) (b_mem_sv p i)
  have e₂ : lF (⟨n, σ, b, c, p'⟩ : Letter K q) = G.pull (lI (⟨n, σ, b, c, p'⟩ : Letter K q))
      (by rw [mem_ofCh]; left; rw [sv_lcomp, Finset.mem_union]; right; exact memv (by rw [lI_val, Fin.val_zero, Nat.add_zero]) (a_mem_sv p' 0))
      (by rw [mem_ofCh]; left; rw [sv_lcomp, Finset.mem_union]; right
          exact memv (by rw [lI_val]; simp only [Fin.val_last, lD]; wo) (b_mem_sv p' 0)) := by
    ext i t
    have ht : t.val ≤ c.as.down.val - b.as.down.val := Nat.le_of_lt_succ t.isLt
    rw [mem_lF, Fl.mem_pull, mem_ofCh, sv_lcomp, Finset.mem_union]
    constructor
    · intro h; exact Or.inl (Or.inr h)
    · rintro ((h | h) | h | h)
      · have h1 := Fin.le_iff_val_le_val.1 (le_of_mem_sv p h).2
        rw [lI_val] at h1
        exact memv (by rw [lI_val]; simp only at h1 ⊢; wo) (a_mem_sv p' i)
      · exact h
      · have := congrArg Fin.val h; rw [lI_val] at this
        exact memv (by rw [lI_val]; simp only [Fin.val_zero] at this ⊢; wo) (a_mem_sv p' i)
      · have := congrArg Fin.val h; rw [lI_val, Fin.val_last] at this
        exact memv (by rw [lI_val]; simp only at this ⊢; wo) (b_mem_sv p' i)
  have hGa : ∀ t : Fin (n + 1), t.val = a.as.down.val → t ∈ G.S 0 := fun t ht =>
    (mem_ofCh _ _ _).2 (Or.inl (memv ht (by rw [sv_lcomp]; exact Finset.mem_union_left _ (a_mem_sv p 0))))
  have hGb : ∀ t : Fin (n + 1), t.val = b.as.down.val → t ∈ G.S 0 := fun t ht =>
    (mem_ofCh _ _ _).2 (Or.inl (memv ht (by rw [sv_lcomp]; exact Finset.mem_union_left _ (b_mem_sv p 0))))
  have hGc : ∀ t : Fin (n + 1), t.val = c.as.down.val → t ∈ G.S 0 := fun t ht =>
    (mem_ofCh _ _ _).2 (Or.inl (memv ht (by rw [sv_lcomp]; exact Finset.mem_union_right _ (b_mem_sv p' 0))))
  unfold normL
  rw [normB_split _ _ _ _ (c.as.down.val - b.as.down.val) hk hj, e₁, e₂, lp_eq, rp_eq,
    pull_eq_of_eq (lF_eq _), pull_eq_of_eq (lF_eq _)]
  congr 1
  · rw [normB_pull_pull σ G _ _ _ _ _ _ (hGa _ (by rw [comp_apply', hv]; simp [ivl_val]))
      (hGb _ (by rw [comp_apply', hv]; simp only [ivl_val, Fin.val_last]; wo))]
    refine normB_pull_same σ G _ _ _ _ _ _ fun s _ => ?_
    unfold lI
    rw [ivl_comp_range, ivl_range]
    constructor
    · rintro ⟨v, h1, h2, rfl⟩
      simp only [ivl_val] at h1 h2 ⊢
      simp only [lD] at h1 h2 ⊢
      wo
    · rintro ⟨h1, h2⟩
      simp only [lD] at h1 h2
      exact ⟨⟨s.val - a.as.down.val, by simp only [lD]; wo⟩, by simp only; wo,
        by simp only; wo, Fin.ext (by simp only [ivl_val]; wo)⟩
  · rw [normB_pull_pull σ G _ _ _ _ _ _ (hGb _ (by rw [comp_apply', hv, ivl_val]; simp only [Fin.val_zero, Fin.val_mk]; omega))
      (hGc _ (by rw [comp_apply', hv, ivl_val]; simp only [Fin.val_last]; first | omega | (simp only [lD]; omega)))]
    refine normB_pull_same σ G _ _ _ _ _ _ fun s _ => ?_
    unfold lI
    rw [ivl_comp_range, ivl_range]
    constructor
    · rintro ⟨v, h1, h2, rfl⟩
      simp only [ivl_val] at h1 h2 ⊢
      simp only [lD] at h1 h2 ⊢
      wo
    · rintro ⟨h1, h2⟩
      simp only [lD] at h1 h2
      exact ⟨⟨s.val - a.as.down.val, by simp only [lD]; wo⟩, by simp only; wo,
        by simp only; wo, Fin.ext (by simp only [ivl_val]; wo)⟩
  all_goals
    rw [Fl.mem_pull]
    first
    | exact hGa _ (by rw [hv, ivl_val]; simp only [Fin.val_zero, Fin.val_last, Fin.val_mk]; omega)
    | exact hGb _ (by rw [hv, ivl_val]; simp only [Fin.val_zero, Fin.val_last, Fin.val_mk]; omega)
    | exact hGc _ (by rw [hv, ivl_val]; simp only [Fin.val_zero, Fin.val_last, Fin.val_mk, lD]; omega)

lemma normL_reidx {q n n' : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (σ : K _⦋n'⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) :
    normL (⟨n, K.map θ.op σ, a, b, p⟩ : Letter K q) =
      normL (⟨n', σ, (tf θ).obj a, (tf θ).obj b, ((tf θ).map a b).app _ p⟩ : Letter K q) := by
  let l₁ : Letter K q := ⟨n, K.map θ.op σ, a, b, p⟩
  let l₂ : Letter K q := ⟨n', σ, (tf θ).obj a, (tf θ).obj b, ((tf θ).map a b).app _ p⟩
  have hab := ab_val p
  have hb := b.as.down.isLt
  have hθ : θ.toOrderHom a.as.down ≤ θ.toOrderHom b.as.down := θ.toOrderHom.monotone (ab_le p)
  have hθv := Fin.le_iff_val_le_val.1 hθ
  have hD₁ : lD l₁ = b.as.down.val - a.as.down.val := rfl
  have hD₂ : lD l₂ = (θ.toOrderHom b.as.down).val - (θ.toOrderHom a.as.down).val := rfl
  have hv₁ : ∀ t, ((lI l₁).toOrderHom t).val = a.as.down.val + t.val := fun t => rfl
  have hv₂ : ∀ t, ((lI l₂).toOrderHom t).val = (θ.toOrderHom a.as.down).val + t.val := fun t => rfl
  have hf : ∀ t, ∃ s, (lI l₂).toOrderHom s = (lI l₁ ≫ θ).toOrderHom t := by
    intro t
    have ht : t.val ≤ lD l₁ := Nat.le_of_lt_succ t.isLt
    have h1 : a.as.down ≤ (lI l₁).toOrderHom t := Fin.le_iff_val_le_val.2 (by rw [hv₁]; wo)
    have h2 : (lI l₁).toOrderHom t ≤ b.as.down := Fin.le_iff_val_le_val.2 (by rw [hv₁]; wo)
    have k1 := Fin.le_iff_val_le_val.1 (θ.toOrderHom.monotone h1)
    have k2 := Fin.le_iff_val_le_val.1 (θ.toOrderHom.monotone h2)
    rw [comp_apply']
    have hlt : (θ.toOrderHom ((lI l₁).toOrderHom t)).val - (θ.toOrderHom a.as.down).val <
        lD l₂ + 1 := by rw [hD₂]; wo
    refine ⟨⟨_, hlt⟩, Fin.ext ?_⟩
    rw [hv₂]; simp only; wo
  obtain ⟨θ', hθ'⟩ := exists_factor (lI l₂) _ hf
  have hv : ∀ t, (θ.toOrderHom a.as.down).val + (θ'.toOrderHom t).val =
      (θ.toOrderHom ((lI l₁).toOrderHom t)).val := fun t => by
    rw [← hv₂, ← comp_apply', hθ', comp_apply']
  have h0 : θ'.toOrderHom 0 = 0 := Fin.ext (by
    have := hv 0
    have e : (lI l₁).toOrderHom 0 = a.as.down := Fin.ext (by rw [hv₁]; rfl)
    rw [e] at this
    rw [Fin.val_zero]
    wo)
  have hl : θ'.toOrderHom (Fin.last _) = Fin.last _ := Fin.ext (by
    have := hv (Fin.last _)
    have e : (lI l₁).toOrderHom (Fin.last _) = b.as.down :=
      Fin.ext (by rw [hv₁, Fin.val_last, hD₁]; wo)
    rw [e] at this
    change _ = lD l₂
    omega)
  have e₁ : K.map (lI l₁).op (K.map θ.op σ) = K.map θ'.op (K.map (lI l₂).op σ) := by
    rw [map_map_op, map_map_op, hθ']
  change normB (lD l₁) (K.map (lI l₁).op (K.map θ.op σ)) (lF l₁) =
    normB (lD l₂) (K.map (lI l₂).op σ) (lF l₂)
  rw [e₁, normB_ep θ' h0 hl]
  refine normB_congr' rfl ?_
  ext i t
  rw [Fl.push_S, Finset.mem_image, mem_lF]
  change _ ↔ _ ∈ sv (((tf θ).map a b).app _ p) i
  rw [sv_tf, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_lF] at hx
    refine ⟨_, hx, Fin.ext ?_⟩
    rw [← hv x, hv₂]
  · rintro ⟨y, hy, hyt⟩
    have hy1 := le_of_mem_sv p hy
    have hya := Fin.le_iff_val_le_val.1 hy1.1
    have hyb := Fin.le_iff_val_le_val.1 hy1.2
    refine ⟨⟨y.val - a.as.down.val, by rw [hD₁]; wo⟩, ?_, Fin.ext ?_⟩
    · rw [mem_lF]; exact memv (by rw [hv₁]; simp only; wo) hy
    · have := hv ⟨y.val - a.as.down.val, by rw [hD₁]; wo⟩
      have e : (lI l₁).toOrderHom ⟨y.val - a.as.down.val, by rw [hD₁]; wo⟩ = y :=
        Fin.ext (by rw [hv₁]; simp only; wo)
      rw [e, hyt, hv₂] at this
      wo

/-! ### The word category and the normal-form functor -/

variable (K) in
/-- **Words of beads** on the vertices of `K`: morphisms are lists, composition is concatenation. -/
structure NW (q : ℕ) : Type u where
  /-- the vertex -/
  v : K _⦋0⦌

instance nwCategory (q : ℕ) : Category (NW K q) where
  Hom _ _ := List (NB K q)
  id _ := []
  comp f g := List.append f g
  id_comp _ := List.nil_append _
  comp_id _ := List.append_nil _
  assoc _ _ _ := List.append_assoc _ _ _

lemma nw_comp {q : ℕ} {x y z : NW K q} (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g = (List.append f g : List (NB K q)) := rfl

lemma nw_id {q : ℕ} (x : NW K q) : 𝟙 x = ([] : List (NB K q)) := rfl

/-- The normal form on letters, as a prefunctor. -/
noncomputable def nfQ (q : ℕ) : Q K q ⥤q NW K q where
  obj x := ⟨x⟩
  map e := normL e.1

lemma nfQ_resp (q : ℕ) (x y : Paths (Q K q)) (f₁ f₂ : x ⟶ y) (h : R K q f₁ f₂) :
    (Paths.lift (nfQ q)).map f₁ = (Paths.lift (nfQ q)).map f₂ := by
  cases h with
  | ident σ a hx =>
    change ([] : List (NB K q)) ++ normL _ = []
    exact normL_ident σ a
  | comp σ a b c p p' hx hy hz =>
    change (([] : List (NB K q)) ++ normL _) ++ normL _ = [] ++ normL _
    rw [List.nil_append, List.nil_append, normL_comp]
  | reidx θ σ a b p h1 h2 =>
    change ([] : List (NB K q)) ++ normL _ = [] ++ normL _
    rw [List.nil_append, List.nil_append, normL_reidx]

/-- **The normal-form functor** `𝔖 K_q ⥤ NW K q`. -/
noncomputable def nfF (q : ℕ) : C K q ⥤ NW K q :=
  CategoryTheory.Quotient.lift (R K q) (Paths.lift (nfQ q)) (nfQ_resp q)

lemma nfF_gen {q : ℕ} {x y : Q K q} (e : x ⟶ y) : (nfF q).map (gen e) = normL e.1 :=
  Paths.lift_toPath (nfQ q) e

end StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
