module

public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Signed words and their zigzag shapes


* `SWord`: finite words `s = (s₁, …, s_n)` in the two signs (`true = +`, `false = -`), including
  the empty word; `SWordCat` (the category `Π`): a map `s → t` is a weakly
  increasing map of positions preserving signs (`SWord.Hom`).
* `Vtx s`: the `n + 1` vertices of a width-zero hammock of shape `s`, numbered in traversal order
  from source (`0`) to target (`last`); `Gen s`: the quiver with one generator for each position
  `p`, from vertex `p` to vertex `p + 1` if `s_p = +` and from `p + 1` to `p` if `s_p = -`.
  Its path category `Shape s = Paths (Vtx s)` is thin (`shape_subsingleton`), and a path from `i` to
  `j` exists exactly when all positions between them have the sign of the direction
  (`Rel`, `rel_of_path`, `nonempty_path_iff`).
* `vmap α`: for a word map `α : s → t`, vertex `k` of `t` goes to vertex `#{i | α i < k}` of `s`,
  so the generator at a position `j` of `t` goes to the (unique) path through the fiber
  `α⁻¹(j)`, in its sign direction; an empty fiber gives an identity.  `shapeMap α` is the
  resulting functor `Shape t ⥤ Shape s`, with `shapeMap_id`, `shapeMap_comp`.
-/

open CategoryTheory

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

/-! ### Words and the category `Π` -/

/-- A finite signed word; `s p = true` is the sign `+`. -/
structure SWord where
  /-- The length. -/
  n : ℕ
  /-- The signs, in traversal order. -/
  s : Fin n → Bool

namespace SWord

/-- A map of words: a weakly increasing map of positions preserving signs. -/
@[ext]
structure Hom (a b : SWord) where
  /-- The map of positions. -/
  f : Fin a.n → Fin b.n
  /-- It is weakly increasing. -/
  mono : Monotone f
  /-- It preserves signs. -/
  sign : ∀ i, b.s (f i) = a.s i

end SWord

/-- The category `Π` of signed words. -/
abbrev SWordCat : Type := SWord

instance : Category SWordCat where
  Hom a b := SWord.Hom a b
  id a := ⟨id, monotone_id, fun _ => rfl⟩
  comp α β := ⟨β.f ∘ α.f, β.mono.comp α.mono, fun i => (β.sign _).trans (α.sign i)⟩

@[simp] lemma id_f (a : SWordCat) : (𝟙 a : SWord.Hom a a).f = id := rfl
@[simp] lemma comp_f {a b c : SWordCat} (α : a ⟶ b) (β : b ⟶ c) :
    (α ≫ β : SWord.Hom a c).f = β.f ∘ α.f := rfl

/-! ### Vertices and generators -/

/-- The vertices `0, …, n` of a width-zero hammock of shape `s`. -/
def Vtx (w : SWord) : Type := Fin (w.n + 1)

/-- A generator: the column at position `p`, forward `p → p+1` for `+`, backward `p+1 → p`
for `-`. -/
structure Gen (w : SWord) (i j : Fin (w.n + 1)) : Type where
  /-- The position. -/
  p : Fin w.n
  /-- Its direction. -/
  cond : (w.s p = true ∧ i = p.castSucc ∧ j = p.succ) ∨
    (w.s p = false ∧ i = p.succ ∧ j = p.castSucc)

instance (w : SWord) : Quiver (Vtx w) where
  Hom i j := Gen w i j

/-- A vertex number, as a vertex. -/
def toV {w : SWord} (i : Fin (w.n + 1)) : Vtx w := i

/-- The shape category `Paths (Vtx s)`. -/
abbrev Shape (w : SWord) : Type := Paths (Vtx w)

instance (w : SWord) (i j : Vtx w) : Subsingleton (i ⟶ j) := by
  constructor
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  have : p = q := by
    rcases hp with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      rcases hq with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact Fin.castSucc_injective _ h1
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; simp at *; omega
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; simp at *; omega
    · exact Fin.succ_injective _ h1
  subst this; rfl

/-- The forward generator at a `+` position. -/
def fwdGen (w : SWord) (p : Fin w.n) (h : w.s p = true) :
    @Quiver.Hom (Vtx w) _ p.castSucc p.succ := ⟨p, Or.inl ⟨h, rfl, rfl⟩⟩

/-- The backward generator at a `-` position. -/
def bwdGen (w : SWord) (p : Fin w.n) (h : w.s p = false) :
    @Quiver.Hom (Vtx w) _ p.succ p.castSucc := ⟨p, Or.inr ⟨h, rfl, rfl⟩⟩

/-- The relation "a path from `i` to `j` exists": forward through `+` positions or backward
through `-` positions. -/
def Rel (w : SWord) (i j : ℕ) : Prop :=
  (i ≤ j ∧ ∀ p : Fin w.n, i ≤ p.val → p.val < j → w.s p = true) ∨
    (j ≤ i ∧ ∀ p : Fin w.n, j ≤ p.val → p.val < i → w.s p = false)

lemma rel_refl (w : SWord) (i : ℕ) : Rel w i i := Or.inl ⟨le_rfl, fun _ h1 h2 => by omega⟩

lemma rel_of_path (w : SWord) {i j : Vtx w} (p : Quiver.Path i j) :
    Rel w (i : Fin (w.n + 1)).val (j : Fin (w.n + 1)).val := by
  induction p with
  | nil => exact rel_refl w _
  | @cons z y p e ih =>
    obtain ⟨q, hq⟩ := e
    rcases hq with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨by omega, fun r hr1 hr2 => ?_⟩
        by_cases hr : r.val < q.val
        · exact h2 r hr1 hr
        · rw [show r = q from Fin.ext (by omega)]; exact hs
      · by_cases hx : (i : Fin (w.n + 1)).val = q.val
        · refine Or.inl ⟨by omega, fun r hr1 hr2 => ?_⟩
          rw [show r = q from Fin.ext (by omega)]; exact hs
        · exact absurd (h2 q le_rfl (by omega)) (by simp [hs])
    · simp only [Fin.val_succ] at ih
      simp only [Fin.val_castSucc]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hx : (i : Fin (w.n + 1)).val = q.val + 1
        · refine Or.inr ⟨by omega, fun r hr1 hr2 => ?_⟩
          rw [show r = q from Fin.ext (by omega)]; exact hs
        · exact absurd (h2 q (by omega) (by omega)) (by simp [hs])
      · refine Or.inr ⟨by omega, fun r hr1 hr2 => ?_⟩
        by_cases hr : r.val = q.val
        · rw [show r = q from Fin.ext hr]; exact hs
        · exact h2 r (by omega) hr2

lemma gen_val (w : SWord) {i j : Vtx w} (e : i ⟶ j) : ∃ q : Fin w.n,
    (w.s q = true ∧ (i : Fin _).val = q.val ∧ (j : Fin _).val = q.val + 1) ∨
      (w.s q = false ∧ (i : Fin _).val = q.val + 1 ∧ (j : Fin _).val = q.val) := by
  obtain ⟨q, hq⟩ := e
  refine ⟨q, ?_⟩
  rcases hq with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
  · exact Or.inl ⟨hs, rfl, rfl⟩
  · exact Or.inr ⟨hs, rfl, rfl⟩

/-- Generators into a vertex `y` from vertices reachable from a common `x` have a common source. -/
lemma gen_source_eq (w : SWord) {x z z' y : Vtx w} (hz : Rel w (x : Fin _).val (z : Fin _).val)
    (hz' : Rel w (x : Fin _).val (z' : Fin _).val) (e : z ⟶ y) (e' : z' ⟶ y) : z = z' := by
  obtain ⟨q, hq⟩ := gen_val w e
  obtain ⟨q', hq'⟩ := gen_val w e'
  apply Fin.ext
  unfold Rel at hz hz'
  rcases hq with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩ <;> rcases hq' with ⟨hs', h1', h2'⟩ | ⟨hs', h1', h2'⟩ <;>
    rcases hz with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hz' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    have aq := a2 q <;> have aq' := a2 q' <;> have bq := b2 q <;> have bq' := b2 q' <;>
    simp only [hs, hs', Bool.false_eq_true, Bool.true_eq_false, imp_false, not_lt,
      implies_true] at aq aq' bq bq' <;> omega

lemma no_loop (w : SWord) {x z : Vtx w} (q : Quiver.Path x z) (e : z ⟶ x) : False := by
  have hz := rel_of_path w q
  obtain ⟨r, hr⟩ := gen_val w e
  unfold Rel at hz
  rcases hr with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩ <;> rcases hz with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    have ar := a2 r <;>
    simp only [hs, Bool.false_eq_true, Bool.true_eq_false, imp_false, not_lt,
      implies_true] at ar <;> omega

/-- **The shape category is thin.** -/
theorem path_subsingleton (w : SWord) {x y : Vtx w} (p q : Quiver.Path x y) : p = q := by
  induction q with
  | nil =>
    cases p with
    | nil => rfl
    | cons p e => exact (no_loop w p e).elim
  | @cons z y q e ih =>
    cases p with
    | nil => exact (no_loop w q e).elim
    | @cons z' _ p e' =>
      have hzz := gen_source_eq w (rel_of_path w p) (rel_of_path w q) e' e
      subst hzz
      rw [ih p, Subsingleton.elim e e']

instance shape_subsingleton (w : SWord) (x y : Shape w) : Subsingleton (x ⟶ y) :=
  ⟨path_subsingleton w⟩

/-- A path from `i` to `j` exists exactly when `Rel`. -/
theorem nonempty_path_iff (w : SWord) (i j : Vtx w) :
    Nonempty (Quiver.Path i j) ↔ Rel w (i : Fin _).val (j : Fin _).val := by
  refine ⟨fun ⟨p⟩ => rel_of_path w p, fun h => ?_⟩
  -- forward and backward paths by induction on the distance
  have fwd : ∀ (k : ℕ) (a : Fin (w.n + 1)) (hk : a.val + k ≤ w.n),
      (∀ p : Fin w.n, a.val ≤ p.val → p.val < a.val + k → w.s p = true) →
      Nonempty (Quiver.Path (toV a : Vtx w) (toV ⟨a.val + k, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro a _ _; exact ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro a hk hs
      obtain ⟨p⟩ := ih a (by omega) (fun p h1 h2 => hs p h1 (by omega))
      have hp := hs ⟨a.val + k, by omega⟩ (by simp) (by simp)
      exact ⟨p.cons (fwdGen w ⟨a.val + k, by omega⟩ hp)⟩
  have bwd : ∀ (k : ℕ) (a : Fin (w.n + 1)) (hk : a.val + k ≤ w.n),
      (∀ p : Fin w.n, a.val ≤ p.val → p.val < a.val + k → w.s p = false) →
      Nonempty (Quiver.Path (toV ⟨a.val + k, by omega⟩ : Vtx w) (toV a)) := by
    intro k
    induction k with
    | zero => intro a _ _; exact ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro a hk hs
      obtain ⟨p⟩ := ih a (by omega) (fun p h1 h2 => hs p h1 (by omega))
      have hp := hs ⟨a.val + k, by omega⟩ (by simp) (by simp)
      exact ⟨(bwdGen w ⟨a.val + k, by omega⟩ hp).toPath.comp p⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨p⟩ := fwd (j.val - i.val) i (by omega) (fun p a b => h2 p a (by omega))
    have : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (w.n + 1)) = j := Fin.ext (by simp; omega)
    exact ⟨this ▸ p⟩
  · obtain ⟨p⟩ := bwd (i.val - j.val) j (by omega) (fun p a b => h2 p a (by omega))
    have : (⟨j.val + (i.val - j.val), by omega⟩ : Fin (w.n + 1)) = i := Fin.ext (by simp; omega)
    exact ⟨this ▸ p⟩

/-! ### The vertex map of a word map -/

/-- Vertex `k` of `t` goes to vertex `#{i | α i < k}` of `s`. -/
def vmap {a b : SWordCat} (α : a ⟶ b) (k : Fin (b.n + 1)) : Fin (a.n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin a.n => (α.f i).val < k.val).card, by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin a.n))
      (fun i : Fin a.n => (α.f i).val < k.val)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega⟩

/-- For a monotone `f`, `f j < k` exactly for the first `#{f < k}` positions. -/
lemma lt_card_iff {m n : ℕ} {f : Fin m → Fin n} (hf : Monotone f) (k : ℕ) (j : Fin m) :
    (f j).val < k ↔ j.val < (Finset.univ.filter fun i : Fin m => (f i).val < k).card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin m => (f i).val < k := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hf hi) hj
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hk
    have hsub : (Finset.univ.filter fun i : Fin m => (f i).val < k) ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hij
      exact hk (lt_of_le_of_lt (hf (not_lt.1 hij)) hi)
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at this
    omega

lemma vmap_val {a b : SWordCat} (α : a ⟶ b) (k : Fin (b.n + 1)) :
    (vmap α k).val = (Finset.univ.filter fun i : Fin a.n => (α.f i).val < k.val).card := rfl

lemma lt_vmap_iff {a b : SWordCat} (α : a ⟶ b) (k : Fin (b.n + 1)) (j : Fin a.n) :
    j.val < (vmap α k).val ↔ (α.f j).val < k.val :=
  (lt_card_iff α.mono k.val j).symm

lemma vmap_ext {m : ℕ} {x y : Fin (m + 1)} (h : ∀ j : Fin m, j.val < x.val ↔ j.val < y.val) :
    x = y := by
  ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := (h ⟨x.val, by omega⟩).2 hlt; simp at this
  · have := (h ⟨y.val, by omega⟩).1 hlt; simp at this

@[simp] lemma vmap_id (a : SWordCat) (k : Fin (a.n + 1)) : vmap (𝟙 a) k = k :=
  vmap_ext fun j => (lt_vmap_iff (𝟙 a) k j).trans Iff.rfl

lemma vmap_comp {a b c : SWordCat} (α : a ⟶ b) (β : b ⟶ c) (k : Fin (c.n + 1)) :
    vmap (α ≫ β) k = vmap α (vmap β k) :=
  vmap_ext fun j => by
    rw [lt_vmap_iff, lt_vmap_iff, lt_vmap_iff]; rfl

@[simp] lemma vmap_zero {a b : SWordCat} (α : a ⟶ b) : vmap α 0 = 0 :=
  vmap_ext fun j => by rw [lt_vmap_iff]; simp

@[simp] lemma vmap_last {a b : SWordCat} (α : a ⟶ b) : vmap α (Fin.last b.n) = Fin.last a.n :=
  vmap_ext fun j => by rw [lt_vmap_iff]; simp [(α.f j).isLt, j.isLt]

/-- The fiber of a position: `#{α < p} ≤ i < #{α ≤ p}` exactly when `α i = p`. -/
lemma mem_fiber_iff {a b : SWordCat} (α : a ⟶ b) (p : Fin b.n) (i : Fin a.n) :
    ((vmap α p.castSucc).val ≤ i.val ∧ i.val < (vmap α p.succ).val) ↔ α.f i = p := by
  rw [← not_lt, lt_vmap_iff, lt_vmap_iff]
  simp only [Fin.val_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨h1, h2⟩; ext; omega
  · rintro rfl; omega

/-- The image of a generator of `t` is related: its fiber has its sign. -/
lemma rel_vmap {a b : SWordCat} (α : a ⟶ b) {i j : Vtx b} (e : i ⟶ j) :
    Rel a (vmap α i).val (vmap α j).val := by
  obtain ⟨p, hp⟩ := e
  have mono : (vmap α p.castSucc).val ≤ (vmap α p.succ).val := by
    rw [vmap_val, vmap_val]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
      Fin.val_succ] at hx ⊢
    omega
  rcases hp with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
  · refine Or.inl ⟨mono, fun r h1 h2 => ?_⟩
    rw [← α.sign r, (mem_fiber_iff α p r).1 ⟨h1, h2⟩, hs]
  · refine Or.inr ⟨mono, fun r h1 h2 => ?_⟩
    rw [← α.sign r, (mem_fiber_iff α p r).1 ⟨h1, h2⟩, hs]

/-- The path through the fiber of a generator (unique, since the shape is thin). -/
noncomputable def fiberPath {a b : SWordCat} (α : a ⟶ b) {i j : Vtx b} (e : i ⟶ j) :
    Quiver.Path (toV (vmap α i) : Vtx a) (toV (vmap α j)) :=
  Classical.choice ((nonempty_path_iff a _ _).2 (rel_vmap α e))

/-- **The functor `Shape t ⥤ Shape s` of a word map `α : s → t`.** -/
noncomputable def shapeMap {a b : SWordCat} (α : a ⟶ b) : Shape b ⥤ Shape a :=
  Paths.lift
    { obj := fun k => toV (vmap α k)
      map := fun e => fiberPath α e }

@[simp] lemma shapeMap_obj {a b : SWordCat} (α : a ⟶ b) (k : Shape b) :
    (shapeMap α).obj k = toV (vmap α k) := rfl

/-- A functor into a thin shape is determined by its object map. -/
lemma shape_functor_ext {C : Type*} [Category C] {w : SWord} {F G : C ⥤ Shape w}
    (h : ∀ X, F.obj X = G.obj X) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

theorem shapeMap_id (a : SWordCat) : shapeMap (𝟙 a) = 𝟭 _ :=
  shape_functor_ext fun k => vmap_id a k

theorem shapeMap_comp {a b c : SWordCat} (α : a ⟶ b) (β : b ⟶ c) :
    shapeMap (α ≫ β) = shapeMap β ⋙ shapeMap α :=
  shape_functor_ext fun k => vmap_comp α β k

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
