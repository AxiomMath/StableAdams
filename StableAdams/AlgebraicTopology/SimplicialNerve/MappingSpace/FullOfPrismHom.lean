module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller

@[expose] public section

/-!
# Coherent full mapping spaces are the prism right-Hom objects

For a simplicial category `C` and objects `x, y` with `K = C(x, y)`, an `n`-simplex of
`Map_{N_hc C}(x, y)` is a map `Δ[n] × Δ[1] → N_hc C`, constantly `x` on the bottom and `y` on the top.
For every chain `z` of `[n] × [1]` the coherent simplex `f(z)` has identity intervals inside the bottom
and the top; a mixed interval `[a, b]` is a cube map, and its value depends only on the pair of normal
flags of its bottom and top coordinates (renormalized at the largest bottom and the smallest top fixed
one), a point of `Wⁿ`. Conversely a map `Wⁿ → K` gives compatible cube data on every chain. Hence
`Map_{N_hc C}(x, y) ≅ R_W K`, and the right pinch corresponds to `ρ*`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentMapRes

universe v u

open SSet CubeNerve Binerve Pinched MappingSpace CoherentHorn

/-! ### Normal flags of monotone families of finite sets -/

section FFlag

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {p q : ℕ}

/-- **The normal flag of a monotone family of nonempty finite sets**: keep the elements above
`r = max S₀`. -/
def fflag (S : Fin (q + 1) → Finset α) (hS : Monotone S) (hne : (S 0).Nonempty) : Flag α q where
  B t := (S t).filter ((S 0).max' hne ≤ ·)
  mono t t' h := Finset.filter_subset_filter _ (hS h)
  r := (S 0).max' hne
  B0 := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hle⟩
      exact le_antisymm (Finset.le_max' _ _ ha) hle
    · rintro rfl
      exact ⟨Finset.max'_mem _ _, le_rfl⟩
  ge t a ha := (Finset.mem_filter.1 ha).2

lemma mem_fflag {S : Fin (q + 1) → Finset α} {hS : Monotone S} {hne : (S 0).Nonempty} {t : Fin (q + 1)} {a : α} :
    a ∈ (fflag S hS hne).B t ↔ a ∈ S t ∧ (S 0).max' hne ≤ a := Finset.mem_filter

lemma fflag_congr {S S' : Fin (q + 1) → Finset α} (h : S = S') (hS : Monotone S) (hne : (S 0).Nonempty)
    (hS' : Monotone S') (hne' : (S' 0).Nonempty) : fflag S hS hne = fflag S' hS' hne' := by
  subst h; rfl

lemma fflag_restrict (S : Fin (q + 1) → Finset α) (hS : Monotone S) (hne : (S 0).Nonempty)
    (v : Fin (p + 1) →o Fin (q + 1)) :
    (fflag S hS hne).restrict v = fflag (fun t => S (v t)) (hS.comp v.monotone) (hne.mono (hS (Fin.zero_le _))) := by
  have hmax : ((fflag S hS hne).B (v 0)).max' ((fflag S hS hne).nonempty _) = (S (v 0)).max' (hne.mono (hS (Fin.zero_le _))) := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun a ha => Finset.le_max' _ _ (mem_fflag.1 ha).1
    · exact Finset.le_max' _ _ (mem_fflag.2 ⟨Finset.max'_mem _ _, Finset.max'_subset _ (hS (Fin.zero_le _))⟩)
  apply Flag.ext'
  funext t
  ext a
  rw [Flag.mem_restrict, hmax, mem_fflag, mem_fflag]
  constructor
  · rintro ⟨⟨ha, -⟩, h⟩
    exact ⟨ha, h⟩
  · rintro ⟨ha, h⟩
    exact ⟨⟨ha, (Finset.max'_subset _ (hS (Fin.zero_le _))).trans h⟩, h⟩

lemma fflag_image (S : Fin (q + 1) → Finset α) (hS : Monotone S) (hne : (S 0).Nonempty) (f : α →o β) :
    (fflag S hS hne).image f = fflag (fun t => (S t).image f) (fun _ _ h => Finset.image_subset_image (hS h))
      (hne.image f) := by
  have hr : ((S 0).image f).max' (hne.image f) = f ((S 0).max' hne) := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact f.monotone (Finset.le_max' _ _ ha)
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem _ _))
  have hr0 : ∀ t, (S 0).max' hne ∈ S t := fun t => hS (Fin.zero_le t) (Finset.max'_mem _ _)
  apply Flag.ext'
  funext t
  ext b
  rw [Flag.image_B, Finset.mem_image]
  refine Iff.trans ?_ (mem_fflag (S := fun t => (S t).image f)).symm
  rw [hr, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, hle⟩ := mem_fflag.1 ha
    exact ⟨⟨a, ha, rfl⟩, f.monotone hle⟩
  · rintro ⟨⟨a, ha, rfl⟩, hle⟩
    rcases le_or_gt ((S 0).max' hne) a with h | h
    · exact ⟨a, mem_fflag.2 ⟨ha, h⟩, rfl⟩
    · exact ⟨(S 0).max' hne, mem_fflag.2 ⟨hr0 t, le_rfl⟩, le_antisymm hle (f.monotone h.le)⟩

/-- **Enlarging the sets below a fixed member of `S₀` does not change the normal flag.** -/
lemma fflag_eq_of_sub (S S' : Fin (q + 1) → Finset α) (hS : Monotone S) (hne : (S 0).Nonempty) (hS' : Monotone S')
    (hne' : (S' 0).Nonempty) (hsub : ∀ t, S t ⊆ S' t) (m : α) (hm : m ∈ S 0)
    (hle : ∀ t a, a ∈ S' t → a ∉ S t → a ≤ m) : fflag S hS hne = fflag S' hS' hne' := by
  have hr : (S' 0).max' hne' = (S 0).max' hne := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun a ha => ?_
      by_cases h : a ∈ S 0
      · exact Finset.le_max' _ _ h
      · exact (hle 0 a ha h).trans (Finset.le_max' _ _ hm)
    · exact Finset.max'_subset _ (hsub 0)
  have hr0 : ∀ t, (S 0).max' hne ∈ S t := fun t => hS (Fin.zero_le t) (Finset.max'_mem _ _)
  apply Flag.ext'
  funext t
  ext a
  rw [mem_fflag, mem_fflag, hr]
  constructor
  · rintro ⟨ha, h⟩; exact ⟨hsub t ha, h⟩
  · rintro ⟨ha, h⟩
    refine ⟨?_, h⟩
    by_contra hn
    have h1 := hle t a ha hn
    have h2 : a = (S 0).max' hne := le_antisymm (h1.trans (Finset.le_max' _ _ hm)) h
    exact hn (h2 ▸ hr0 t)

lemma mem_image_lin {γ : Type*} (f : γ → β) (S : Finset γ) (b : β) : b ∈ S.image f ↔ ∃ a ∈ S, f a = b :=
  Finset.mem_image

lemma mem_image_flag {f : α →o β} {F : Flag α q} {t : Fin (q + 1)} {b : β} :
    b ∈ (F.image f).B t ↔ ∃ a ∈ F.B t, f a = b := Finset.mem_image

lemma fflag_self (F : Flag α q) : fflag F.B F.mono (F.nonempty 0) = F := by
  have hr : (F.B 0).max' (F.nonempty 0) = F.r := (Flag.r_eq_max' F).symm
  apply Flag.ext'
  funext t
  ext a
  rw [mem_fflag, hr]
  exact ⟨fun h => h.1, fun h => ⟨h, F.ge t a h⟩⟩

end FFlag

/-! ### The prism resolution in an arbitrary universe -/

/-- **Pairs of normal flags** `(B, T)` with `max B_q ≤ min T_q`, labels in universe `v`. -/
structure WPU (n q : ℕ) where
  /-- the positive flag -/
  P : Flag (Lb.{v} n) q
  /-- the negative flag -/
  N : Flag (Lb.{v} n)ᵒᵈ q
  le : ∀ a ∈ P.B (Fin.last q), ∀ b ∈ N.B (Fin.last q), a ≤ OrderDual.ofDual b

lemma WPU.ext' {n q : ℕ} {a b : WPU.{v} n q} (h1 : a.P = b.P) (h2 : a.N = b.N) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

/-- **`Wⁿ`** in universe `v`. -/
def WU (n : ℕ) : SSet.{v} where
  obj U := WPU.{v} n U.unop.len
  map θ := ↾fun w => ⟨w.P.restrict θ.unop.toOrderHom, w.N.restrict θ.unop.toOrderHom, fun a ha b hb =>
    w.le a (w.P.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ ha)) b
      (w.N.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ hb))⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun w => WPU.ext' (Flag.restrict_id _) (Flag.restrict_id _)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun w =>
    WPU.ext' (Flag.restrict_comp _ _ _).symm (Flag.restrict_comp _ _ _).symm

lemma WU_map_P (n : ℕ) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (w : (WU.{v} n).obj U) :
    ((WU.{v} n).map θ w).P = w.P.restrict θ.unop.toOrderHom := rfl

lemma WU_map_N (n : ℕ) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (w : (WU.{v} n).obj U) :
    ((WU.{v} n).map θ w).N = w.N.restrict θ.unop.toOrderHom := rfl

/-- Ordinal maps act on `Wⁿ` by direct images. -/
def WMapU {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : WU.{v} m ⟶ WU.{v} n where
  app _ := ↾fun w => ⟨w.P.image α.toOrderHom.uliftMap, w.N.image α.toOrderHom.uliftMap.dual, fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := mem_image_flag.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image_flag.1 hb
    exact α.toOrderHom.uliftMap.monotone (w.le a' ha' b' hb')⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun w =>
    WPU.ext' (Flag.image_restrict _ _ _) (Flag.image_restrict _ _ _)

lemma WMapU_id (n : ℕ) : WMapU (𝟙 ⦋n⦌) = 𝟙 (WU.{v} n) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun w => WPU.ext' (Flag.image_id _) (Flag.image_id _))

lemma WMapU_comp {l m n : ℕ} (α : ⦋l⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) :
    WMapU (α ≫ β) = (WMapU α ≫ WMapU β : WU.{v} l ⟶ WU.{v} n) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun w =>
    WPU.ext' (Flag.image_comp α.toOrderHom.uliftMap β.toOrderHom.uliftMap _).symm
      (Flag.image_comp α.toOrderHom.uliftMap.dual β.toOrderHom.uliftMap.dual _).symm)

/-- **`ρ : Wⁿ → Sⁿ₊`** forgets the negative flag. -/
def rhoU (n : ℕ) : WU.{v} n ⟶ SpU.{v} n where
  app _ := ↾fun w => w.P
  naturality _ _ _ := rfl

/-- **`R_W K`**: the `n`-simplices are the maps `Wⁿ → K`, operators by direct images. -/
def RW (K : SSet.{v}) : SSet.{max u v} where
  obj U := ULift.{u} (WU.{v} U.unop.len ⟶ K)
  map θ := ↾fun g => ULift.up (WMapU θ.unop ≫ g.down)
  map_id U := by
    ext g : 3
    apply ULift.ext
    change WMapU (𝟙 ⦋U.unop.len⦌) ≫ g.down = g.down
    rw [WMapU_id, Category.id_comp]
  map_comp θ θ' := by
    ext g : 3
    apply ULift.ext
    change WMapU (θ'.unop ≫ θ.unop) ≫ g.down = WMapU θ'.unop ≫ WMapU θ.unop ≫ g.down
    rw [WMapU_comp, Category.assoc]

/-- **`ρ* : R_{S₊} K → R_W K`**. -/
def rhoStar (K : SSet.{v}) : RS.{v, u} K ⟶ RW.{v, u} K where
  app U := ↾fun g => ULift.up (rhoU _ ≫ g.down)
  naturality _ _ _ := rfl

/-! ### The flag pair of a mixed interval of a chain -/

lemma glue_at' {J : Type v} [LinearOrder J] (a c b : J) {U : SimplexCategoryᵒᵖ} (L : (Cube (CubeNerve.Int a c)).obj U)
    (R : (Cube (CubeNerve.Int c b)).obj U) (w : CubeNerve.Int a b) :
    cv ((glue a c b).app U ((L, R) : (Cube (CubeNerve.Int a c) ⊗ Cube (CubeNerve.Int c b) : SSet.{v}).obj U)) w =
      if h : w.1 < c then cv L ⟨w.1, w.2.1, h⟩ else if h' : c < w.1 then cv R ⟨w.1, h', w.2.2⟩ else CubeNerve.cst 1 U :=
  rfl

section Chains

variable {n q : ℕ} (z : Fin (q + 1) →o Fin (n + 1) × Fin 2)

lemma bot_le_top {s s' : Fin (q + 1)} (hs : (z s).2 = 0) (hs' : (z s').2 = 1) : (z s).1 ≤ (z s').1 := by
  rcases le_total s s' with h | h
  · exact (z.monotone h).1
  · have := (z.monotone h).2
    rw [hs, hs'] at this
    exact absurd this (by decide)

lemma snd_eq_zero_or_one (e : Fin 2) : e = 0 ∨ e = 1 := by
  rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with h | h <;> simp [h]

variable (a b : T.{v} q)

open scoped Classical in
/-- **The bottom one-sets** of a cube point of the interval `(a, b)`: the base `z(a)` and the
first coordinates of the bottom vertices whose coordinate is one. -/
noncomputable def botS {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (t : Fin (U.unop.len + 1)) : Finset (Lb.{v} n) :=
  insert (ULift.up (z a.as.down).1) ((Finset.univ.filter fun s : CubeNerve.Int a.as b.as =>
    (z s.1.down).2 = 0 ∧ ival (cv X s) t = 1).image fun s => ULift.up (z s.1.down).1)

open scoped Classical in
/-- **The top one-sets**, in the reversed order. -/
noncomputable def topS {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (t : Fin (U.unop.len + 1)) : Finset (Lb.{v} n)ᵒᵈ :=
  insert (OrderDual.toDual (ULift.up (z b.as.down).1)) ((Finset.univ.filter fun s : CubeNerve.Int a.as b.as =>
    (z s.1.down).2 = 1 ∧ ival (cv X s) t = 1).image fun s => OrderDual.toDual (ULift.up (z s.1.down).1))

variable {z a b}

lemma mem_botS {U : SimplexCategoryᵒᵖ} {X : (Cube (CubeNerve.Int a.as b.as)).obj U} {t : Fin (U.unop.len + 1)}
    {l : Lb.{v} n} : l ∈ botS z a b X t ↔ l = ULift.up (z a.as.down).1 ∨
      ∃ s : CubeNerve.Int a.as b.as, (z s.1.down).2 = 0 ∧ ival (cv X s) t = 1 ∧ ULift.up (z s.1.down).1 = l := by
  classical
  unfold botS
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨s, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, h1, h2, h3⟩
  · rintro (h | ⟨s, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, ⟨h1, h2⟩, h3⟩

lemma mem_topS {U : SimplexCategoryᵒᵖ} {X : (Cube (CubeNerve.Int a.as b.as)).obj U} {t : Fin (U.unop.len + 1)}
    {l : (Lb.{v} n)ᵒᵈ} : l ∈ topS z a b X t ↔ l = OrderDual.toDual (ULift.up (z b.as.down).1) ∨
      ∃ s : CubeNerve.Int a.as b.as, (z s.1.down).2 = 1 ∧ ival (cv X s) t = 1 ∧
        OrderDual.toDual (ULift.up (z s.1.down).1) = l := by
  classical
  unfold topS
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨s, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, h1, h2, h3⟩
  · rintro (h | ⟨s, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, ⟨h1, h2⟩, h3⟩

lemma botS_mono {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    Monotone (botS (n := n) z a b X) := fun t t' h l hl => by
  rcases mem_botS.1 hl with h1 | ⟨s, h1, h2, h3⟩
  · exact mem_botS.2 (Or.inl h1)
  · exact mem_botS.2 (Or.inr ⟨s, h1, ival_mono _ h h2, h3⟩)

lemma topS_mono {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    Monotone (topS (n := n) z a b X) := fun t t' h l hl => by
  rcases mem_topS.1 hl with h1 | ⟨s, h1, h2, h3⟩
  · exact mem_topS.2 (Or.inl h1)
  · exact mem_topS.2 (Or.inr ⟨s, h1, ival_mono _ h h2, h3⟩)

lemma botS_ne {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) (t : Fin (U.unop.len + 1)) :
    (botS (n := n) z a b X t).Nonempty := ⟨_, mem_botS.2 (Or.inl rfl)⟩

lemma topS_ne {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U) (t : Fin (U.unop.len + 1)) :
    (topS (n := n) z a b X t).Nonempty := ⟨_, mem_topS.2 (Or.inl rfl)⟩

lemma botS_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (X : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (t : Fin (V.unop.len + 1)) :
    botS (n := n) z a b ((Cube (CubeNerve.Int a.as b.as)).map θ X) t = botS z a b X (θ.unop.toOrderHom t) := rfl

lemma topS_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (X : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (t : Fin (V.unop.len + 1)) :
    topS (n := n) z a b ((Cube (CubeNerve.Int a.as b.as)).map θ X) t = topS z a b X (θ.unop.toOrderHom t) := rfl

variable (z a b)

/-- **The flag pair of a mixed interval cube point**: the normal flags of the bottom and top
one-sets. -/
noncomputable def mzF (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) {U : SimplexCategoryᵒᵖ}
    (X : (Cube (CubeNerve.Int a.as b.as)).obj U) : WPU.{v} n U.unop.len :=
  ⟨fflag (botS z a b X) (botS_mono X) (botS_ne X 0),
    fflag (topS z a b X) (topS_mono X) (topS_ne X 0), fun l hl l' hl' => by
      obtain ⟨hl, -⟩ := mem_fflag.1 hl
      obtain ⟨hl', -⟩ := mem_fflag.1 hl'
      have key : ∀ {s s' : Fin (q + 1)}, (z s).2 = 0 → (z s').2 = 1 →
          (ULift.up (z s).1 : Lb.{v} n) ≤ ULift.up (z s').1 := fun h h' => bot_le_top z h h'
      rcases mem_botS.1 hl with rfl | ⟨s, hs, -, rfl⟩ <;>
      rcases mem_topS.1 hl' with rfl | ⟨s', hs', -, rfl⟩
      · exact key ha hb
      · exact key ha hs'
      · exact key hs hb
      · exact key hs hs'⟩

lemma mzF_map (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    mzF.{v} (n := n) z a b ha hb ((Cube (CubeNerve.Int a.as b.as)).map θ X) = (WU.{v} n).map θ (mzF z a b ha hb X) := by
  apply WPU.ext'
  · change fflag (botS z a b ((Cube (CubeNerve.Int a.as b.as)).map θ X)) (botS_mono _) (botS_ne _ 0) =
      (fflag (botS z a b X) (botS_mono X) (botS_ne X 0)).restrict θ.unop.toOrderHom
    rw [fflag_restrict]
    exact fflag_congr (funext (botS_map θ X)) _ _ _ _
  · change fflag (topS z a b ((Cube (CubeNerve.Int a.as b.as)).map θ X)) (topS_mono _) (topS_ne _ 0) =
      (fflag (topS z a b X) (topS_mono X) (topS_ne X 0)).restrict θ.unop.toOrderHom
    rw [fflag_restrict]
    exact fflag_congr (funext (topS_map θ X)) _ _ _ _

/-- **The flag pair map** `(Δ[1])^{(a, b)} → Wⁿ` of a mixed interval. -/
noncomputable def Mz (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) :
    Cube (CubeNerve.Int a.as b.as) ⟶ WU.{v} n where
  app U := ↾fun X => mzF z a b ha hb X
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun X => mzF_map z a b ha hb θ X

lemma Mz_P (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) {U : SimplexCategoryᵒᵖ}
    (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    ((Mz (n := n) z a b ha hb).app U X).P = fflag (botS z a b X) (botS_mono X) (botS_ne X 0) := rfl

lemma Mz_N (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) {U : SimplexCategoryᵒᵖ}
    (X : (Cube (CubeNerve.Int a.as b.as)).obj U) :
    ((Mz (n := n) z a b ha hb).app U X).N = fflag (topS z a b X) (topS_mono X) (topS_ne X 0) := rfl

lemma glue_Mz_bot (a c b : T.{v} q) (h₁ : a.as < c.as) (h₂ : c.as < b.as) (ha : (z a.as.down).2 = 0)
    (hb : (z b.as.down).2 = 1) (hc : (z c.as.down).2 = 0) :
    glue a.as c.as b.as ≫ Mz (n := n) z a b ha hb = snd _ _ ≫ Mz z c b hc hb := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun LR => ?_)
  obtain ⟨L, R⟩ := LR
  set G := (glue a.as c.as b.as).app U ((L, R) : (Cube (CubeNerve.Int a.as c.as) ⊗ Cube (CubeNerve.Int c.as b.as) : SSet.{v}).obj U)
  have hGc : ival (cv G ⟨c.as, h₁, h₂⟩) = fun _ => 1 := by
    funext t
    refine (congrArg (fun X => ival X t) (glue_at' a.as c.as b.as L R ⟨c.as, h₁, h₂⟩)).trans ?_
    dsimp only
    rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]; rfl
  have hGR : ∀ (s : CubeNerve.Int a.as b.as) (h : c.as < s.1), cv G s = cv R ⟨s.1, h, s.2.2⟩ := fun s h => by
    refine (glue_at' a.as c.as b.as L R s).trans ?_
    rw [dite_eq_right (not_lt.2 h.le), dite_eq_left h]
  apply WPU.ext'
  · change fflag (botS z a b G) (botS_mono G) (botS_ne G 0) = fflag (botS z c b R) (botS_mono R) (botS_ne R 0)
    refine (fflag_eq_of_sub _ _ _ _ _ _ (fun t l hl => ?_) (ULift.up (z c.as.down).1) (mem_botS.2 (Or.inl rfl))
      (fun t l hl hn => ?_)).symm
    · rcases mem_botS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · exact mem_botS.2 (Or.inr ⟨⟨c.as, h₁, h₂⟩, hc, congrFun hGc t, rfl⟩)
      · exact mem_botS.2 (Or.inr ⟨⟨s.1, h₁.trans s.2.1, s.2.2⟩, hs, by rw [hGR _ s.2.1]; exact h1, rfl⟩)
    · rcases mem_botS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · exact (z.monotone (show a.as.down ≤ c.as.down from h₁.le)).1
      · rcases lt_trichotomy s.1 c.as with h | h | h
        · exact (z.monotone (show s.1.down ≤ c.as.down from h.le)).1
        · change (z s.1.down).1 ≤ (z c.as.down).1; rw [h]
        · exact absurd (mem_botS.2 (Or.inr ⟨⟨s.1, h, s.2.2⟩, hs, by rw [← hGR s h]; exact h1, rfl⟩)) hn
  · change fflag (topS z a b G) (topS_mono G) (topS_ne G 0) = fflag (topS z c b R) (topS_mono R) (topS_ne R 0)
    refine fflag_congr (funext fun t => Finset.ext fun l => ?_) _ _ _ _
    rw [mem_topS, mem_topS]
    constructor
    · rintro (h | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h
      · have hcs : c.as < s.1 := by
          by_contra hn
          have := (z.monotone (show s.1.down ≤ c.as.down from not_lt.1 hn)).2
          rw [hs, hc] at this; exact absurd this (by decide)
        exact Or.inr ⟨⟨s.1, hcs, s.2.2⟩, hs, by rw [← hGR s hcs]; exact h1, rfl⟩
    · rintro (h | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨s.1, h₁.trans s.2.1, s.2.2⟩, hs, by rw [hGR _ s.2.1]; exact h1, rfl⟩

lemma glue_Mz_top (a c b : T.{v} q) (h₁ : a.as < c.as) (h₂ : c.as < b.as) (ha : (z a.as.down).2 = 0)
    (hb : (z b.as.down).2 = 1) (hc : (z c.as.down).2 = 1) :
    glue a.as c.as b.as ≫ Mz (n := n) z a b ha hb = fst _ _ ≫ Mz z a c ha hc := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun LR => ?_)
  obtain ⟨L, R⟩ := LR
  set G := (glue a.as c.as b.as).app U ((L, R) : (Cube (CubeNerve.Int a.as c.as) ⊗ Cube (CubeNerve.Int c.as b.as) : SSet.{v}).obj U)
  have hGc : ival (cv G ⟨c.as, h₁, h₂⟩) = fun _ => 1 := by
    funext t
    refine (congrArg (fun X => ival X t) (glue_at' a.as c.as b.as L R ⟨c.as, h₁, h₂⟩)).trans ?_
    dsimp only
    rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]; rfl
  have hGL : ∀ (s : CubeNerve.Int a.as b.as) (h : s.1 < c.as), cv G s = cv L ⟨s.1, s.2.1, h⟩ := fun s h => by
    refine (glue_at' a.as c.as b.as L R s).trans ?_
    rw [dite_eq_left h]
  apply WPU.ext'
  · change fflag (botS z a b G) (botS_mono G) (botS_ne G 0) = fflag (botS z a c L) (botS_mono L) (botS_ne L 0)
    refine fflag_congr (funext fun t => Finset.ext fun l => ?_) _ _ _ _
    rw [mem_botS, mem_botS]
    constructor
    · rintro (h | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h
      · have hsc : s.1 < c.as := by
          by_contra hn
          have := (z.monotone (show c.as.down ≤ s.1.down from not_lt.1 hn)).2
          rw [hs, hc] at this; exact absurd this (by decide)
        exact Or.inr ⟨⟨s.1, s.2.1, hsc⟩, hs, by rw [← hGL s hsc]; exact h1, rfl⟩
    · rintro (h | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨s.1, s.2.1, s.2.2.trans h₂⟩, hs, by rw [hGL _ s.2.2]; exact h1, rfl⟩
  · change fflag (topS z a b G) (topS_mono G) (topS_ne G 0) = fflag (topS z a c L) (topS_mono L) (topS_ne L 0)
    refine (fflag_eq_of_sub _ _ _ _ _ _ (fun t l hl => ?_) (OrderDual.toDual (ULift.up (z c.as.down).1))
      (mem_topS.2 (Or.inl rfl)) (fun t l hl hn => ?_)).symm
    · rcases mem_topS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · exact mem_topS.2 (Or.inr ⟨⟨c.as, h₁, h₂⟩, hc, congrFun hGc t, rfl⟩)
      · exact mem_topS.2 (Or.inr ⟨⟨s.1, s.2.1, s.2.2.trans h₂⟩, hs, by rw [hGL _ s.2.2]; exact h1, rfl⟩)
    · rcases mem_topS.1 hl with rfl | ⟨s, hs, h1, rfl⟩
      · exact OrderDual.toDual_le_toDual.2 (z.monotone (show c.as.down ≤ b.as.down from h₂.le)).1
      · rcases lt_trichotomy s.1 c.as with h | h | h
        · exact absurd (mem_topS.2 (Or.inr ⟨⟨s.1, s.2.1, h⟩, hs, by rw [← hGL s h]; exact h1, rfl⟩)) hn
        · change OrderDual.toDual (ULift.up.{v} (z s.1.down).1) ≤ OrderDual.toDual (ULift.up.{v} (z c.as.down).1); rw [h]
        · exact OrderDual.toDual_le_toDual.2 (z.monotone (show c.as.down ≤ s.1.down from h.le)).1

lemma ival_dir_one {J K : Type v} [LinearOrder J] [LinearOrder K] (φ : J →o K) (a b : SimplicialThickening J)
    (h : a.as ≤ b.as) {U : SimplexCategoryᵒᵖ} (X : (Cube (CubeNerve.Int a.as b.as)).obj U)
    (w' : CubeNerve.Int (φ a.as) (φ b.as)) (t : Fin (U.unop.len + 1)) :
    ival (cv ((dir φ a b h).app U X) w') t = 1 ↔ ∃ s : CubeNerve.Int a.as b.as, φ s.1 = w'.1 ∧ ival (cv X s) t = 1 := by
  classical
  change (stdSimplex.objEquiv _).toOrderHom t = 1 ↔ _
  rw [dir_val]
  split_ifs with h'
  · exact ⟨fun _ => h', fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by decide), fun e => absurd e h'⟩

/-- **Operators act on the flag pairs through direct images of cubes.** -/
lemma dir_Mz {p : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (a b : T.{v} p) (h : a.as ≤ b.as)
    (ha : (z (θ.toOrderHom a.as.down)).2 = 0) (hb : (z (θ.toOrderHom b.as.down)).2 = 1) :
    dir θ.toOrderHom.uliftMap a b h ≫ Mz (n := n) z ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ ha hb =
      Mz (z.comp θ.toOrderHom) a b ha hb := by
  set φ : ULift.{v} (Fin (p + 1)) →o ULift.{v} (Fin (q + 1)) := θ.toOrderHom.uliftMap
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  apply WPU.ext'
  · refine fflag_congr (funext fun t => Finset.ext fun l => ?_) (botS_mono _) (botS_ne _ 0) (botS_mono X) (botS_ne X 0)
    rw [mem_botS, mem_botS]
    constructor
    · rintro (hl | ⟨w', hw, h1, rfl⟩)
      · exact Or.inl hl
      · obtain ⟨s, hs, h2⟩ := (ival_dir_one φ a b h X w' t).1 h1
        have e : w'.1.down = θ.toOrderHom s.1.down := by rw [← hs]; rfl
        refine Or.inr ⟨s, ?_, h2, ?_⟩
        · change (z (θ.toOrderHom s.1.down)).2 = 0; rw [← e]; exact hw
        · change ULift.up (z (θ.toOrderHom s.1.down)).1 = ULift.up (z w'.1.down).1; rw [e]
    · rintro (hl | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl hl
      · have hle1 : φ a.as ≤ φ s.1 := φ.monotone s.2.1.le
        have hle2 : φ s.1 ≤ φ b.as := φ.monotone s.2.2.le
        rcases hle1.lt_or_eq with h3 | h3
        · rcases hle2.lt_or_eq with h4 | h4
          · exact Or.inr ⟨⟨φ s.1, h3, h4⟩, hs, (ival_dir_one φ a b h X _ t).2 ⟨s, rfl, h1⟩, rfl⟩
          · exfalso
            have : (z (θ.toOrderHom s.1.down)).2 = (z (θ.toOrderHom b.as.down)).2 := by
              change (z (φ s.1).down).2 = (z (φ b.as).down).2; rw [h4]
            change (z (θ.toOrderHom s.1.down)).2 = 0 at hs
            rw [hs, hb] at this; exact absurd this (by decide)
        · left
          change ULift.up (z (φ s.1).down).1 = ULift.up (z (φ a.as).down).1; rw [h3]
  · refine fflag_congr (funext fun t => Finset.ext fun l => ?_) (topS_mono _) (topS_ne _ 0) (topS_mono X) (topS_ne X 0)
    rw [mem_topS, mem_topS]
    constructor
    · rintro (hl | ⟨w', hw, h1, rfl⟩)
      · exact Or.inl hl
      · obtain ⟨s, hs, h2⟩ := (ival_dir_one φ a b h X w' t).1 h1
        have e : w'.1.down = θ.toOrderHom s.1.down := by rw [← hs]; rfl
        refine Or.inr ⟨s, ?_, h2, ?_⟩
        · change (z (θ.toOrderHom s.1.down)).2 = 1; rw [← e]; exact hw
        · change OrderDual.toDual (ULift.up (z (θ.toOrderHom s.1.down)).1) = OrderDual.toDual (ULift.up (z w'.1.down).1)
          rw [e]
    · rintro (hl | ⟨s, hs, h1, rfl⟩)
      · exact Or.inl hl
      · have hle1 : φ a.as ≤ φ s.1 := φ.monotone s.2.1.le
        have hle2 : φ s.1 ≤ φ b.as := φ.monotone s.2.2.le
        rcases hle2.lt_or_eq with h4 | h4
        · rcases hle1.lt_or_eq with h3 | h3
          · exact Or.inr ⟨⟨φ s.1, h3, h4⟩, hs, (ival_dir_one φ a b h X _ t).2 ⟨s, rfl, h1⟩, rfl⟩
          · exfalso
            have : (z (θ.toOrderHom s.1.down)).2 = (z (θ.toOrderHom a.as.down)).2 := by
              change (z (φ s.1).down).2 = (z (φ a.as).down).2; rw [h3]
            change (z (θ.toOrderHom s.1.down)).2 = 1 at hs
            rw [hs, ha] at this; exact absurd this (by decide)
        · left
          change OrderDual.toDual (ULift.up (z (φ s.1).down).1) = OrderDual.toDual (ULift.up (z (φ b.as).down).1)
          rw [h4]

/-- The chain `(α × 1) ∘ z`. -/
abbrev zmap {m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : Fin (q + 1) →o Fin (m + 1) × Fin 2 :=
  (OrderHom.prodMap α.toOrderHom OrderHom.id).comp z

/-- **Ordinal maps act on the flag pairs by direct images.** -/
lemma Mz_image {m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (ha : (z a.as.down).2 = 0) (hb : (z b.as.down).2 = 1) :
    Mz (n := n) z a b ha hb ≫ WMapU.{v} α = Mz (zmap z α) a b ha hb := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun X => ?_)
  apply WPU.ext'
  · change (fflag (botS z a b X) (botS_mono X) (botS_ne X 0)).image α.toOrderHom.uliftMap = _
    rw [fflag_image]
    refine fflag_congr (funext fun t => Finset.ext fun l => ?_) _ _ (botS_mono X) (botS_ne X 0)
    rw [mem_image_lin, mem_botS]
    constructor
    · rintro ⟨l', hl', rfl⟩
      rcases mem_botS.1 hl' with rfl | ⟨s, hs, h1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, hs, h1, rfl⟩
    · rintro (rfl | ⟨s, hs, h1, rfl⟩)
      · exact ⟨_, mem_botS.2 (Or.inl rfl), rfl⟩
      · exact ⟨_, mem_botS.2 (Or.inr ⟨s, hs, h1, rfl⟩), rfl⟩
  · change (fflag (topS z a b X) (topS_mono X) (topS_ne X 0)).image α.toOrderHom.uliftMap.dual = _
    rw [fflag_image]
    refine fflag_congr (funext fun t => Finset.ext fun l => ?_) _ _ (topS_mono X) (topS_ne X 0)
    rw [mem_image_lin, mem_topS]
    constructor
    · rintro ⟨l', hl', rfl⟩
      rcases mem_topS.1 hl' with rfl | ⟨s, hs, h1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, hs, h1, rfl⟩
    · rintro (rfl | ⟨s, hs, h1, rfl⟩)
      · exact ⟨_, mem_topS.2 (Or.inl rfl), rfl⟩
      · exact ⟨_, mem_topS.2 (Or.inr ⟨s, hs, h1, rfl⟩), rfl⟩

end Chains

/-! ### The coherent simplex of a chain -/

section CoherentW

variable {O : Type u} [EnrichedCategory SSet.{v} O]

lemma tensor_unit_comp {X Y : SSet.{v}} {p q r : O} (hqr : q = r)
    (g : X ⟶ EnrichedCategory.Hom (V := SSet.{v}) p q) :
    (g ⊗ₘ (toUnit Y ≫ eId SSet.{v} q ≫ eqToHom (by rw [hqr]))) ≫ eComp SSet.{v} p q r =
      fst X Y ≫ g ≫ eqToHom (by rw [hqr]) := by
  subst hqr
  simp only [eqToHom_refl, Category.comp_id]
  rw [show (g ⊗ₘ (toUnit Y ≫ eId SSet.{v} q)) = (g ⊗ₘ toUnit Y) ≫ (𝟙 _ ⊗ₘ eId SSet.{v} q) by
    rw [tensorHom_comp_tensorHom, Category.comp_id], tensor_toUnit, id_tensorHom]
  simp only [Category.assoc, e_comp_id, Category.comp_id]

variable (x y : (hcNerve.{v, u} O) _⦋0⦌) {n q : ℕ} (z : Fin (q + 1) →o Fin (n + 1) × Fin 2)

/-- The objects along a chain: `x` on the bottom, `y` on the top. -/
def obz (t : T.{v} q) : O := if (z t.as.down).2 = 0 then vo x else vo y

variable {x y z}

lemma obz_bot {t : T.{v} q} (h : (z t.as.down).2 = 0) : obz x y z t = vo x := ite_eq_left h

lemma obz_top {t : T.{v} q} (h : (z t.as.down).2 = 1) : obz x y z t = vo y := ite_eq_right (by rw [h]; decide)

lemma obz_same {a b : T.{v} q} (hab : a.as ≤ b.as) (hm : ¬ ((z a.as.down).2 = 0 ∧ (z b.as.down).2 = 1)) :
    obz x y z a = obz x y z b := by
  have hle := (z.monotone (show a.as.down ≤ b.as.down from hab)).2
  rcases snd_eq_zero_or_one (z a.as.down).2 with ha | ha <;>
  rcases snd_eq_zero_or_one (z b.as.down).2 with hb | hb
  · rw [obz_bot ha, obz_bot hb]
  · exact absurd ⟨ha, hb⟩ hm
  · rw [ha, hb] at hle; exact absurd hle (by decide)
  · rw [obz_top ha, obz_top hb]

variable (x y z)

/-- **The cube data of a map** `g : Wⁿ → K` **along a chain** `z`: identities on the bottom and top
intervals, the flag pair followed by `g` on the mixed ones. -/
noncomputable def Dz (g : WU.{v} n ⟶ KH x y) : CubeData (ULift.{v} (Fin (q + 1))) O where
  x := obz x y z
  f a b h := if hm : (z a.as.down).2 = 0 ∧ (z b.as.down).2 = 1 then
      Mz z a b hm.1 hm.2 ≫ g ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q)
        (obz_bot hm.1).symm (obz_top hm.2).symm)
    else toUnit _ ≫ eId SSet.{v} (obz x y z a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (obz x y z a) q) (obz_same h hm))
  f_id a := by
    rw [dite_eq_right (fun hm => by rw [hm.1] at hm; exact absurd hm.2 (by decide))]
    simp
  comp a c b h₁ h₂ := by
    have hac := (z.monotone (show a.as.down ≤ c.as.down from h₁.le)).2
    have hcb := (z.monotone (show c.as.down ≤ b.as.down from h₂.le)).2
    rcases snd_eq_zero_or_one (z a.as.down).2 with ha | ha <;>
    rcases snd_eq_zero_or_one (z c.as.down).2 with hc | hc <;>
    rcases snd_eq_zero_or_one (z b.as.down).2 with hb | hb
    · -- bottom
      rw [dite_eq_right (fun h => by rw [hb] at h; exact absurd h.2 (by decide)),
        dite_eq_right (fun h => by rw [hc] at h; exact absurd h.2 (by decide)),
        dite_eq_right (fun h => by rw [hb] at h; exact absurd h.2 (by decide))]
      refine Eq.trans ?_ (unit_tensor_comp ((obz_bot ha).trans (obz_bot hc).symm) _).symm
      rw [← Category.assoc, toUnit_unique (glue _ _ _ ≫ toUnit _) (snd _ _ ≫ toUnit _)]
      simp only [Category.assoc, eqToHom_trans]
      congr 1
      exact idl_congr ((obz_bot ha).trans (obz_bot hc).symm) _ _
    · -- bottom, bottom, top
      rw [dite_eq_left ⟨ha, hb⟩, dite_eq_right (fun h => by rw [hc] at h; exact absurd h.2 (by decide)), dite_eq_left ⟨hc, hb⟩]
      refine Eq.trans ?_ (unit_tensor_comp ((obz_bot ha).trans (obz_bot hc).symm) _).symm
      have := glue_Mz_bot z a c b h₁ h₂ ha hb hc
      simp only [Category.assoc] at this ⊢
      rw [reassoc_of% this, eqToHom_trans]
    · rw [hc, hb] at hcb; exact absurd hcb (by decide)
    · -- bottom, top, top
      rw [dite_eq_left ⟨ha, hb⟩, dite_eq_left ⟨ha, hc⟩, dite_eq_right (fun h => by rw [hc] at h; exact absurd h.1 (by decide))]
      refine Eq.trans ?_ (tensor_unit_comp ((obz_top hc).trans (obz_top hb).symm) _).symm
      have := glue_Mz_top z a c b h₁ h₂ ha hb hc
      simp only [Category.assoc] at this ⊢
      rw [reassoc_of% this, eqToHom_trans]
    · rw [ha, hc] at hac; exact absurd hac (by decide)
    · rw [ha, hc] at hac; exact absurd hac (by decide)
    · rw [hc, hb] at hcb; exact absurd hcb (by decide)
    · -- top
      rw [dite_eq_right (fun h => by rw [ha] at h; exact absurd h.1 (by decide)),
        dite_eq_right (fun h => by rw [ha] at h; exact absurd h.1 (by decide)),
        dite_eq_right (fun h => by rw [hc] at h; exact absurd h.1 (by decide))]
      refine Eq.trans ?_ (unit_tensor_comp ((obz_top ha).trans (obz_top hc).symm) _).symm
      rw [← Category.assoc, toUnit_unique (glue _ _ _ ≫ toUnit _) (snd _ _ ≫ toUnit _)]
      simp only [Category.assoc, eqToHom_trans]
      congr 1
      exact idl_congr ((obz_top ha).trans (obz_top hc).symm) _ _

/-- **The coherent simplex of `g` along the chain `z`.** -/
noncomputable def Psiz (g : WU.{v} n ⟶ KH x y) : (hcNerve.{v, u} O).obj (op ⦋q⦌) := ofData _ O (Dz x y z g)

variable {x y z}

lemma Dz_f_mix (g : WU.{v} n ⟶ KH x y) (a b : T.{v} q) (h : a.as ≤ b.as)
    (hm : (z a.as.down).2 = 0 ∧ (z b.as.down).2 = 1) :
    (Dz x y z g).f a b h = Mz z a b hm.1 hm.2 ≫ g ≫ eqToHom (congrArg₂ (fun p q => EnrichedCategory.Hom (V := SSet.{v}) p q)
        (obz_bot hm.1).symm (obz_top hm.2).symm) := dite_eq_left hm

lemma Dz_f_id (g : WU.{v} n ⟶ KH x y) (a b : T.{v} q) (h : a.as ≤ b.as)
    (hm : ¬ ((z a.as.down).2 = 0 ∧ (z b.as.down).2 = 1)) :
    (Dz x y z g).f a b h = toUnit _ ≫ eId SSet.{v} (obz x y z a) ≫
      eqToHom (congrArg (fun q => EnrichedCategory.Hom (V := SSet.{v}) (obz x y z a) q) (obz_same h hm)) := dite_eq_right hm

/-- **The coherent simplices of `g` form a simplicial map**: restriction of chains is restriction of
coherent simplices. -/
lemma Psiz_comp {p : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (g : WU.{v} n ⟶ KH x y) :
    Psiz x y (z.comp θ.toOrderHom) g = (hcNerve.{v, u} O).map θ.op (Psiz x y z g) := by
  refine eq_of_toData (obz x y (z.comp θ.toOrderHom)) (fun _ => rfl) (fun _ => rfl) fun a b hab => ?_
  refine (comp_eqToHom_self _ _).trans ((?_ : _ = _).trans (comp_eqToHom_self _ _).symm)
  refine (toData_ofData_f _ a b hab).trans ?_
  refine Eq.trans ?_ (toData_comp θ.toOrderHom.uliftMap (ofData _ O (Dz x y z g)) a b hab).symm
  rw [toData_ofData_f]
  by_cases hm : (z (θ.toOrderHom a.as.down)).2 = 0 ∧ (z (θ.toOrderHom b.as.down)).2 = 1
  · rw [Dz_f_mix g a b hab hm, Dz_f_mix g ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ _ hm]
    exact (congrArg (· ≫ g ≫ eqToHom _) (dir_Mz z θ a b hab hm.1 hm.2).symm).trans (Category.assoc _ _ _)
  · rw [Dz_f_id g a b hab hm, Dz_f_id g ⟨θ.toOrderHom.uliftMap a.as⟩ ⟨θ.toOrderHom.uliftMap b.as⟩ _ hm]
    exact (comp_toUnit_assoc' _ _).symm

/-- **Direct images of flag pairs correspond to `α × 1` on chains.** -/
lemma Psiz_image {m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (g : WU.{v} m ⟶ KH x y) :
    Psiz x y z (WMapU α ≫ g) = Psiz x y (zmap z α) g := by
  refine eq_of_toData (obz x y z) (fun _ => rfl) (fun _ => rfl) fun a b hab => ?_
  refine (comp_eqToHom_self _ _).trans ((?_ : _ = _).trans (comp_eqToHom_self _ _).symm)
  refine (toData_ofData_f (Dz x y z (WMapU α ≫ g)) a b hab).trans
    ((?_ : _ = _).trans (toData_ofData_f (Dz x y (zmap z α) g) a b hab).symm)
  by_cases hm : (z a.as.down).2 = 0 ∧ (z b.as.down).2 = 1
  · rw [Dz_f_mix _ a b hab hm, Dz_f_mix (z := zmap z α) g a b hab hm]
    simp only [← Category.assoc]
    rw [Mz_image]
    exact rfl
  · rw [Dz_f_id _ a b hab hm, Dz_f_id (z := zmap z α) g a b hab hm]
    rfl

end CoherentW

/-! ### The map `R_W K → Map_{N_hc C}(x, y)` -/

section PsiW

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}

/-- The chain `[q] → [n] × [1]` of a simplex of the prism. -/
abbrev chainOf.{w} {U : SimplexCategoryᵒᵖ} (w : ((Δ[n] : SSet.{w}) ⊗ Δ[1]).obj U) :
    Fin (U.unop.len + 1) →o Fin (n + 1) × Fin 2 :=
  prodStdSimplex.objEquiv (n := U.unop.len) w

/-- **The prism map of** `g : Wⁿ → K`. -/
noncomputable def PsiWm (g : WU.{v} n ⟶ KH x y) : (Δ[n] : SSet.{max u v}) ⊗ Δ[1] ⟶ hcNerve.{v, u} O where
  app U := ↾fun w => Psiz x y (chainOf w) g
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun w => Psiz_comp (z := chainOf w) θ.unop g

lemma PsiWm_app {U : SimplexCategoryᵒᵖ} (g : WU.{v} n ⟶ KH x y) (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj U) :
    (PsiWm g).app U w = Psiz x y (chainOf w) g := rfl

lemma PsiWm_bot (g : WU.{v} n ⟶ KH x y) : endIncl ⦋n⦌ 0 ≫ PsiWm g = SSet.const x := by
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun u => ?_)
  change Psiz x y (chainOf ((endIncl ⦋n⦌ 0).app V u)) g = (hcNerve.{v, u} O).map (V.unop.const ⦋0⦌ 0).op x
  refine eq_of_toData (fun _ => vo x) (fun t => obz_bot (x := x) (y := y)
    (z := chainOf ((endIncl ⦋n⦌ 0).app V u)) (t := t) rfl) (fun _ => rfl) fun a b hab => ?_
  refine ((congrArg (· ≫ eqToHom _) (toData_ofData_f _ a b hab)).trans ?_).trans
    (congrArg (· ≫ eqToHom _) (toData_cst _ rfl a b hab rfl)).symm
  rw [Dz_f_id g a b hab (fun h => absurd h.2 (by
    change (0 : Fin 2) ≠ 1; decide))]
  exact idl_congr' (obz_bot rfl) _ _ _ _

lemma PsiWm_top (g : WU.{v} n ⟶ KH x y) : endIncl ⦋n⦌ 1 ≫ PsiWm g = SSet.const y := by
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun u => ?_)
  change Psiz x y (chainOf ((endIncl ⦋n⦌ 1).app V u)) g = (hcNerve.{v, u} O).map (V.unop.const ⦋0⦌ 0).op y
  refine eq_of_toData (fun _ => vo y) (fun t => obz_top (x := x) (y := y)
    (z := chainOf ((endIncl ⦋n⦌ 1).app V u)) (t := t) rfl) (fun _ => rfl) fun a b hab => ?_
  refine ((congrArg (· ≫ eqToHom _) (toData_ofData_f _ a b hab)).trans ?_).trans
    (congrArg (· ≫ eqToHom _) (toData_cst _ rfl a b hab rfl)).symm
  rw [Dz_f_id g a b hab (fun h => absurd h.1 (by
    change (1 : Fin 2) ≠ 0; decide))]
  exact idl_congr' (obz_top rfl) _ _ _ _

/-- **The simplex of `Map_{N_hc C}(x, y)` of** `g : Wⁿ → K`. -/
noncomputable def PsiF (g : WU.{v} n ⟶ KH x y) : (FMap x y).obj (op ⦋n⦌) := ⟨PsiWm g, PsiWm_bot g, PsiWm_top g⟩

/-- **`Ψ` is simplicial.** -/
lemma PsiF_natural {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (g : WU.{v} n ⟶ KH x y) :
    (FMap x y).map α.op (PsiF g) = PsiF (WMapU α ≫ g) := by
  apply Subtype.ext
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun w => ?_)
  change Psiz x y (chainOf ((stdSimplex.map α ▷ Δ[1]).app V w)) g = Psiz x y (chainOf w) (WMapU α ≫ g)
  rw [Psiz_image]
  rfl

end PsiW

/-! ### Simplices of `Map_{N_hc C}(x, y)` along chains -/

section FChains

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}
  (f : (FMap x y).obj (op ⦋n⦌))

lemma endIncl_app_eq.{r} (e : Fin 2) {U : SimplexCategoryᵒᵖ} (w : ((Δ[n] : SSet.{r}) ⊗ Δ[1]).obj U)
    (hw : ∀ t, (chainOf w t).2 = e) : (endIncl ⦋n⦌ e).app U w.1 = w := by
  obtain ⟨w1, w2⟩ := w
  refine Prod.ext rfl ?_
  apply stdSimplex.objEquiv.injective
  ext t : 3
  exact (hw t).symm

/-- On the bottom, `f` is constantly `x`. -/
lemma f_app_bot {U : SimplexCategoryᵒᵖ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj U) (hw : ∀ t, (chainOf w t).2 = 0) :
    f.1.app U w = (hcNerve.{v, u} O).map (U.unop.const ⦋0⦌ 0).op x := by
  rw [← endIncl_app_eq 0 w hw]
  exact congrArg (fun F => F.app U w.1) f.2.1

/-- On the top, `f` is constantly `y`. -/
lemma f_app_top {U : SimplexCategoryᵒᵖ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj U) (hw : ∀ t, (chainOf w t).2 = 1) :
    f.1.app U w = (hcNerve.{v, u} O).map (U.unop.const ⦋0⦌ 0).op y := by
  rw [← endIncl_app_eq 1 w hw]
  exact congrArg (fun F => F.app U w.1) f.2.2

/-- **The objects of `f` along a chain** are `x` on the bottom and `y` on the top. -/
lemma f_obj {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (t : T.{v} q) :
    (f.1.app (op ⦋q⦌) w).obj t = obz x y (chainOf w) t := by
  obtain ⟨⟨i⟩⟩ := t
  have h1 : (f.1.app (op ⦋q⦌) w).obj ⟨ULift.up i⟩ =
      ((hcNerve.{v, u} O).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ i).op (f.1.app (op ⦋q⦌) w)).obj ⟨ULift.up 0⟩ := rfl
  rw [h1, ← NatTrans.naturality_apply f.1 (SimplexCategory.const ⦋0⦌ ⦋q⦌ i).op w]
  rcases snd_eq_zero_or_one (chainOf w i).2 with h | h
  · rw [f_app_bot f _ (fun t => h), obz_bot h]; rfl
  · rw [f_app_top f _ (fun t => h), obz_top h]; rfl

end FChains

/-! ### Constant intervals give identity cube maps -/

section IntervalId

variable {O : Type u} [EnrichedCategory SSet.{v} O]

lemma idl_congr'' {X A B : SSet.{v}} {p p' : O} (hp : p = p')
    (h1 : EnrichedCategory.Hom (V := SSet.{v}) p p = A) (h2 : A = B)
    (h3 : EnrichedCategory.Hom (V := SSet.{v}) p' p' = B) :
    (toUnit X ≫ eId SSet.{v} p ≫ eqToHom h1) ≫ eqToHom h2 = toUnit X ≫ eId SSet.{v} p' ≫ eqToHom h3 := by
  subst hp h1 h2
  simp

/-- The interval embedding `[k] → [q]`, `s ↦ a + s`. -/
def intEmb {q : ℕ} (a : Fin (q + 1)) (k : ℕ) (hk : a.val + k ≤ q) : ⦋k⦌ ⟶ ⦋q⦌ :=
  SimplexCategory.mkHom ⟨fun s => ⟨a.val + s.val, by have := s.2; omega⟩, fun s s' h => by
    change a.val + s.val ≤ a.val + s'.val
    have : s.val ≤ s'.val := h
    omega⟩

lemma intEmb_apply {q : ℕ} (a : Fin (q + 1)) (k : ℕ) (hk : a.val + k ≤ q) (s : Fin (k + 1)) :
    ((intEmb a k hk).toOrderHom s).val = a.val + s.val := rfl

/-- **A coherent simplex constant on an interval has identity cube maps there.** -/
lemma toData_interval_id {q : ℕ} (G : EnrichedFunctor SSet.{v} (T.{v} q) O) (a : Fin (q + 1)) (k : ℕ)
    (hk : a.val + k ≤ q) (z0 : (hcNerve.{v, u} O) _⦋0⦌)
    (hG : (hcNerve.{v, u} O).map (intEmb a k hk).op G = (hcNerve.{v, u} O).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op z0)
    (a₁ b₁ : T.{v} q) (ha : a₁.as.down = a) (hb : b₁.as.down.val = a.val + k) (h : a₁.as ≤ b₁.as)
    (hobj : G.obj a₁ = G.obj b₁) :
    (toData _ O G).f a₁ b₁ h = toUnit _ ≫ eId SSet.{v} (G.obj a₁) ≫
      eqToHom (congrArg (fun r => EnrichedCategory.Hom (V := SSet.{v}) (G.obj a₁) r) hobj) := by
  set ι := intEmb a k hk
  set φ : ULift.{v} (Fin (k + 1)) →o ULift.{v} (Fin (q + 1)) := ι.toOrderHom.uliftMap
  have hφ : ∀ s : Fin (k + 1), (φ (ULift.up s)).down.val = a.val + s.val := fun s => rfl
  have hφinj : Function.Injective φ := fun s s' e => by
    obtain ⟨s⟩ := s; obtain ⟨s'⟩ := s'
    have := congrArg (fun r : ULift.{v} (Fin (q + 1)) => r.down.val) e
    change a.val + s.val = a.val + s'.val at this
    apply ULift.ext; apply Fin.ext
    change s.val = s'.val
    omega
  have h0 : (⟨ULift.up 0⟩ : T.{v} k).as ≤ (⟨ULift.up (Fin.last k)⟩ : T.{v} k).as := Fin.zero_le _
  have hobj' : ((SimplicialThickening.functor φ).comp SSet.{v} G).obj ⟨ULift.up 0⟩ =
      ((SimplicialThickening.functor φ).comp SSet.{v} G).obj ⟨ULift.up (Fin.last k)⟩ := by
    have := congrArg (fun F : EnrichedFunctor SSet.{v} (T.{v} k) O => (F.obj ⟨ULift.up 0⟩, F.obj ⟨ULift.up (Fin.last k)⟩)) hG
    exact (congrArg Prod.fst this).trans (congrArg Prod.snd this).symm
  have hG' : (SimplicialThickening.functor φ).comp SSet.{v} G =
      (hcNerve.{v, u} O).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op z0 := hG
  have key := toData_comp φ G ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last k)⟩ h0
  rw [toData_cst _ hG' _ _ h0 hobj'] at key
  have hfull : ∀ w : CubeNerve.Int (φ (ULift.up 0)) (φ (ULift.up (Fin.last k))),
      ∃ s : CubeNerve.Int (ULift.up 0) (ULift.up (Fin.last k)), φ s.1 = w.1 := by
    intro w
    have h1 : a.val < w.1.down.val := by have := w.2.1; change (φ (ULift.up 0)).down < w.1.down at this; rw [Fin.lt_def, hφ] at this; simpa using this
    have h2 : w.1.down.val < a.val + k := by have := w.2.2; change w.1.down < (φ (ULift.up (Fin.last k))).down at this; rw [Fin.lt_def, hφ] at this; simpa using this
    refine ⟨⟨ULift.up ⟨w.1.down.val - a.val, by omega⟩, ?_, ?_⟩, ?_⟩
    · change (0 : Fin (k + 1)) < ⟨w.1.down.val - a.val, _⟩; rw [Fin.lt_def]; simp; omega
    · change (⟨w.1.down.val - a.val, _⟩ : Fin (k + 1)) < Fin.last k; rw [Fin.lt_def]; simp; omega
    · apply ULift.ext; apply Fin.ext; rw [hφ]; simp; omega
  have := isIso_dir φ hφinj ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last k)⟩ h0 hfull
  have hu : toUnit (Cube (CubeNerve.Int (⟨ULift.up 0⟩ : T.{v} k).as (⟨ULift.up (Fin.last k)⟩ : T.{v} k).as)) =
      dir φ ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last k)⟩ h0 ≫ toUnit _ := toUnit_unique _ _
  rw [hu, Category.assoc] at key
  have key2 := ((cancel_epi _).1 key).symm
  have e1 : (⟨φ (ULift.up 0)⟩ : T.{v} q) = a₁ := by
    obtain ⟨⟨a₁⟩⟩ := a₁; change a₁ = a at ha; subst ha
    apply congrArg; apply ULift.ext; apply Fin.ext; rw [hφ]; simp
  have e2 : (⟨φ (ULift.up (Fin.last k))⟩ : T.{v} q) = b₁ := by
    obtain ⟨⟨b₁⟩⟩ := b₁; change b₁.val = _ at hb
    apply congrArg; apply ULift.ext; apply Fin.ext; rw [hφ]; simp [hb]
  subst e1 e2
  exact key2

end IntervalId

/-! ### The transported simplices of `f` -/

section TF

variable {O : Type u} [EnrichedCategory SSet.{v} O] {x y : (hcNerve.{v, u} O) _⦋0⦌} {n : ℕ}
  (f : (FMap x y).obj (op ⦋n⦌))

/-- The simplex of `f` on a chain, with objects transported to `x, …, x, y, …, y`. -/
def TF {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) : EnrichedFunctor SSet.{v} (T.{v} q) O :=
  tr (f.1.app _ w) (obz x y (chainOf w)) (f_obj f w)

/-- **Bottom and top intervals of `f` are identities.** -/
lemma TF_id {q : ℕ} (w : ((Δ[n] : SSet.{max u v}) ⊗ Δ[1]).obj (op ⦋q⦌)) (a b : T.{v} q) (h : a.as ≤ b.as)
    (hm : ¬ ((chainOf w a.as.down).2 = 0 ∧ (chainOf w b.as.down).2 = 1)) :
    (toData _ O (TF f w)).f a b h = toUnit _ ≫ eId SSet.{v} (obz x y (chainOf w) a) ≫
      eqToHom (congrArg (fun r => EnrichedCategory.Hom (V := SSet.{v}) (obz x y (chainOf w) a) r) (obz_same h hm)) := by
  have hab : a.as.down.val ≤ b.as.down.val := h
  set k := b.as.down.val - a.as.down.val
  have hk : a.as.down.val + k ≤ q := by have := b.as.down.2; omega
  have hobj : (f.1.app _ w).obj a = (f.1.app _ w).obj b := (f_obj f w a).trans ((obz_same h hm).trans (f_obj f w b).symm)
  have hmono : ∀ s : Fin (k + 1), a.as.down ≤ (intEmb a.as.down k hk).toOrderHom s ∧
      (intEmb a.as.down k hk).toOrderHom s ≤ b.as.down := fun s => by
    constructor
    · change a.as.down.val ≤ a.as.down.val + s.val; omega
    · change a.as.down.val + s.val ≤ b.as.down.val; have := s.2; omega
  have key : (toData _ O (f.1.app _ w)).f a b h = toUnit _ ≫ eId SSet.{v} ((f.1.app _ w).obj a) ≫
      eqToHom (congrArg (fun r => EnrichedCategory.Hom (V := SSet.{v}) ((f.1.app _ w).obj a) r) hobj) := by
    by_cases hb : (chainOf w b.as.down).2 = 0
    · have hG : (hcNerve.{v, u} O).map (intEmb a.as.down k hk).op (f.1.app _ w) =
          (hcNerve.{v, u} O).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op x := by
        rw [← NatTrans.naturality_apply f.1]
        refine f_app_bot f _ fun s => ?_
        have := (chainOf w).monotone (hmono s).2
        exact le_antisymm (hb ▸ this.2) (Fin.zero_le _)
      exact toData_interval_id _ _ k hk x hG a b rfl (by omega) h hobj
    · have ha : (chainOf w a.as.down).2 = 1 := by
        rcases snd_eq_zero_or_one (chainOf w a.as.down).2 with ha | ha
        · rcases snd_eq_zero_or_one (chainOf w b.as.down).2 with hb' | hb'
          · exact absurd hb' hb
          · exact absurd ⟨ha, hb'⟩ hm
        · exact ha
      have hG : (hcNerve.{v, u} O).map (intEmb a.as.down k hk).op (f.1.app _ w) =
          (hcNerve.{v, u} O).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op y := by
        rw [← NatTrans.naturality_apply f.1]
        refine f_app_top f _ fun s => ?_
        have := (chainOf w).monotone (hmono s).1
        exact le_antisymm (Fin.le_last _) (ha ▸ this.2)
      exact toData_interval_id _ _ k hk y hG a b rfl (by omega) h hobj
  refine (toData_tr (f.1.app _ w) (obz x y (chainOf w)) (f_obj f w) a b h).trans ?_
  rw [key]
  exact idl_congr'' (f_obj f w a) _ _ _

end TF

end CoherentMapRes


end StableAdams.SectionedFibrationClassification
