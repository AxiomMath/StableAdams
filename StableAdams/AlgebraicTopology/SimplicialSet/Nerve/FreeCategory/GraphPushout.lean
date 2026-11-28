module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.FreeLength
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Attachment
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.GraphRetraction
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.GraphHomotopyPushout
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.FreeLength
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pushouts of graphs of categories with free lengths, from arrow data

Generic. For a category `C` with a free length `L`, the graph `Fl L 1 ⊆ N C` consists of the
chains of total length `≤ 1`.

* **`fl1_rep`**: every `n`-simplex of the graph is `θ^* (mk₁ e)` for its total arrow `e` and some
  `θ : [n] → [1]` (constant chains and one-generator chains padded by identities);
* `lift_rep`: such a simplex lies in the image of a functor as soon as its total arrow does;
* `len_init`: inside a graph simplex, a functor preserving the length of the total arrow preserves
  the lengths of all initial arrows;
* **`graph_isPushout`**: a commutative square of categories with free lengths
  `j : A ⥤ V`, `i : A ⥤ B`, `r : V ⥤ D`, `s : B ⥤ D` (with `N i`, `N r` monomorphisms, `i`, `r`
  length preserving, `i` surjective on objects) induces a pushout square of graphs as soon as
  (Hd) every arrow of `D` of length `≤ 1` is the image of such an arrow of `V` or of `B`,
  (He) an arrow of `B` of length `≤ 1` whose image comes from `V` comes from `A`,
  (Hf) `s` is injective, and (Hf') length preserving, on generators of `B` not coming from `A`.

The content is about arrows only; the simplicial bookkeeping is `fl1_rep`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

section Rep

variable {C : Type u} [Category.{u} C] (L : FreeLen C)

lemma len_mk1 {x y : C} (f : x ⟶ y) (a b : Fin 2) (h : a ≤ b) :
    L.len (ar (ComposableArrows.mk₁ f) a b h) = if a = b then 0 else L.len f := by
  match a, b, h with
  | 0, 0, _ => exact L.len_id _
  | 0, 1, _ => rfl
  | 1, 1, _ => exact L.len_id _
  | 1, 0, h => exact absurd h (by decide)

lemma tl_mk1 {x y : C} (f : x ⟶ y) : tl L (ComposableArrows.mk₁ f) = L.len f := rfl

lemma heq_comp_of_heq_id {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (e : y = z) (h : HEq g (𝟙 y)) :
    HEq (f ≫ g) f := by
  subst e
  rw [eq_of_heq h, Category.comp_id]

/-- **Graph simplices are pulled back from edges.** -/
theorem fl1_rep {n : ℕ} (σ : ComposableArrows C n) (hσ : tl L σ ≤ 1) :
    ∃ θ : ⦋n⦌ ⟶ ⦋1⦌, σ = (nerve C).map θ.op
      (ComposableArrows.mk₁ (ar σ 0 (Fin.last n) (Fin.zero_le _))) := by
  let ℓ : Fin (n + 1) → ℕ := fun j => L.len (ar σ 0 j (Fin.zero_le _))
  have hℓ : ∀ j, ℓ j ≤ 1 := fun j => (len_ar_le L σ 0 j _).trans hσ
  have hmono : Monotone (fun j => (⟨ℓ j, by have := hℓ j; omega⟩ : Fin 2)) := by
    intro a b hab
    change ℓ a ≤ ℓ b
    have := len_ar_add L σ 0 a b (Fin.zero_le _) hab
    change L.len (ar σ 0 b _) = _ at this
    change L.len (ar σ 0 a _) ≤ L.len (ar σ 0 b _)
    omega
  let θ : ⦋n⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨_, hmono⟩
  have hθ : ∀ j, (θ.toOrderHom j).val = ℓ j := fun _ => rfl
  have hℓ0 : ℓ 0 = 0 := by
    change L.len (ar σ 0 0 le_rfl) = 0
    rw [ar_self, L.len_id]
  refine ⟨θ, ?_⟩
  let f := ar σ 0 (Fin.last n) (Fin.zero_le _)
  have hθ0 : θ.toOrderHom 0 = 0 := Fin.ext ((hθ 0).trans hℓ0)
  refine chain_ext L ?_ ?_ ?_ ?_
  · change σ.obj 0 = (ComposableArrows.mk₁ f).obj (θ.toOrderHom 0)
    rw [hθ0]; rfl
  · change σ.obj (Fin.last n) = (ComposableArrows.mk₁ f).obj (θ.toOrderHom (Fin.last n))
    rcases Nat.lt_or_ge (ℓ (Fin.last n)) 1 with h | h
    · have h0 : ℓ (Fin.last n) = 0 := by omega
      have hl : θ.toOrderHom (Fin.last n) = 0 := Fin.ext ((hθ _).trans h0)
      rw [hl]
      exact (L.eq_id f h0).1.symm
    · have hl : θ.toOrderHom (Fin.last n) = 1 :=
        Fin.ext (show ℓ (Fin.last n) = 1 by have := hℓ (Fin.last n); omega)
      rw [hl]; rfl
  · rw [ar_nerveMap]
    rcases Nat.lt_or_ge (ℓ (Fin.last n)) 1 with h | h
    · have h0 : ℓ (Fin.last n) = 0 := by omega
      have hl : θ.toOrderHom (Fin.last n) = 0 := Fin.ext ((hθ _).trans h0)
      refine (L.eq_id f h0).2.trans ?_
      refine HEq.trans ?_ (ar_heq (ComposableArrows.mk₁ f) hθ0.symm hl.symm (le_refl (0 : Fin 2)) _)
      exact heq_of_eq (ar_self (ComposableArrows.mk₁ f) 0).symm
    · have hl : θ.toOrderHom (Fin.last n) = 1 :=
        Fin.ext (show ℓ (Fin.last n) = 1 by have := hℓ (Fin.last n); omega)
      exact ar_heq (ComposableArrows.mk₁ f) hθ0.symm hl.symm (Fin.zero_le 1) _
  · intro j
    rw [ar_nerveMap]
    refine Eq.trans ?_ (len_mk1 L f (θ.toOrderHom 0) (θ.toOrderHom j) _).symm
    change ℓ j = _
    by_cases hj : θ.toOrderHom 0 = θ.toOrderHom j
    · simp only [hj, ↓reduceIte]
      have := congrArg Fin.val hj
      rw [hθ, hθ, hℓ0] at this
      exact this.symm
    · simp only [hj, ↓reduceIte]
      have h1 : ℓ j ≠ 0 := fun h => hj (Fin.ext (by rw [hθ, hθ, hℓ0, h]))
      have h2 := hℓ j
      have h3 : ℓ j ≤ ℓ (Fin.last n) := by
        have := len_ar_add L σ 0 j (Fin.last n) (Fin.zero_le _) (Fin.le_last _)
        change ℓ (Fin.last n) = ℓ j + _ at this
        omega
      have h4 := hℓ (Fin.last n)
      change ℓ j = ℓ (Fin.last n)
      omega

/-- The image of an arrow under a functor, as a predicate on arrows of the target. -/
def InIm {A B : Type u} [Category.{u} A] [Category.{u} B] (G : A ⥤ B) {b₀ b₁ : B}
    (f : b₀ ⟶ b₁) : Prop :=
  ∃ (a₀ a₁ : A) (g : a₀ ⟶ a₁), G.obj a₀ = b₀ ∧ G.obj a₁ = b₁ ∧ HEq (G.map g) f

lemma mk1_heq {x y x' y' : C} (f : x ⟶ y) (f' : x' ⟶ y') (hx : x = x') (hy : y = y')
    (h : HEq f f') : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f' := by
  subst hx hy
  rw [eq_of_heq h]

lemma map_mk1 {D : Type u} [Category.{u} D] (G : C ⥤ D) {x y : C} (f : x ⟶ y) :
    ComposableArrows.mk₁ f ⋙ G = ComposableArrows.mk₁ (G.map f) :=
  ComposableArrows.ext₁ rfl rfl (by simp)

/-- **Lifting graph simplices whose total arrow lifts.** -/
lemma lift_rep {A : Type u} [Category.{u} A] (LA : FreeLen A) (G : A ⥤ C) {n : ℕ}
    (θ : ⦋n⦌ ⟶ ⦋1⦌) {a₀ a₁ : A} (g : a₀ ⟶ a₁) (hg : LA.len g ≤ 1) :
    ∃ τ : ComposableArrows A n, tl LA τ ≤ 1 ∧
      τ ⋙ G = (nerve C).map θ.op (ComposableArrows.mk₁ (G.map g)) := by
  refine ⟨(nerve A).map θ.op (ComposableArrows.mk₁ g), ?_, ?_⟩
  · rw [tl_nerveMap]
    exact (len_ar_le LA _ _ _ _).trans hg
  · have := NatTrans.naturality_apply (nerveMap G) θ.op (ComposableArrows.mk₁ g)
    change _ = (nerve C).map θ.op (ComposableArrows.mk₁ g ⋙ G) at this
    rw [map_mk1] at this
    exact this

end Rep

section LenInit

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (LC : FreeLen C) (LD : FreeLen D)

lemma len_map_heq_id (F : C ⥤ D) {x y : C} (f : x ⟶ y) (h : LC.len f = 0) :
    LD.len (F.map f) = 0 := by
  obtain ⟨e, he⟩ := LC.eq_id f h
  subst e
  rw [eq_of_heq he, F.map_id, LD.len_id]

/-- **Initial arrows of a graph simplex keep their lengths.** -/
lemma len_init (F : C ⥤ D) {n : ℕ} (σ : ComposableArrows C n) (hσ : tl LC σ ≤ 1)
    (hF : LD.len (F.map (ar σ 0 (Fin.last n) (Fin.zero_le _))) = tl LC σ) (j : Fin (n + 1)) :
    LD.len (F.map (ar σ 0 j (Fin.zero_le _))) = LC.len (ar σ 0 j (Fin.zero_le _)) := by
  have hadd := len_ar_add LC σ 0 j (Fin.last n) (Fin.zero_le _) (Fin.le_last _)
  change tl LC σ = _ at hadd
  rcases Nat.eq_zero_or_pos (LC.len (ar σ 0 j (Fin.zero_le _))) with h | h
  · rw [h]; exact len_map_heq_id LC LD F _ h
  · have h2 : LC.len (ar σ j (Fin.last n) (Fin.le_last _)) = 0 := by omega
    obtain ⟨e, he⟩ := LC.eq_id _ h2
    have h3 : HEq (ar σ 0 (Fin.last n) (Fin.zero_le _)) (ar σ 0 j (Fin.zero_le _)) := by
      have := ar_comp σ 0 j (Fin.last n) (Fin.zero_le _) (Fin.le_last _)
      rw [show ar σ 0 (Fin.last n) (Fin.zero_le _) = _ from this]
      exact heq_comp_of_heq_id _ _ e he
    have h4 := LD.len_heq rfl (congrArg F.obj e) (map_heq_of (F := F) rfl e h3.symm)
    rw [h4, hF]
    omega

end LenInit


section PO

variable {A B V D : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} V] [Category.{u} D]
  (LA : FreeLen A) (LB : FreeLen B) (LV : FreeLen V) (LD : FreeLen D)
  (j : A ⥤ V) (i : A ⥤ B) (r : V ⥤ D) (s : B ⥤ D)

/-- The image of an arrow of length `≤ 1`. -/
def InIm1 {X Y : Type u} [Category.{u} X] [Category.{u} Y] (G : X ⥤ Y) (LX : FreeLen X)
    {y₀ y₁ : Y} (f : y₀ ⟶ y₁) : Prop :=
  ∃ (x₀ x₁ : X) (g : x₀ ⟶ x₁), LX.len g ≤ 1 ∧ G.obj x₀ = y₀ ∧ G.obj x₁ = y₁ ∧ HEq (G.map g) f

lemma chain_heq {X X' Y : Type u} [Category.{u} X] [Category.{u} X'] [Category.{u} Y] {F : X ⥤ Y}
    {G : X' ⥤ Y} {n : ℕ} {σ : ComposableArrows X n} {σ' : ComposableArrows X' n} (h : σ ⋙ F = σ' ⋙ G) (a b : Fin (n + 1))
    (hab : a ≤ b) : F.obj (σ.obj a) = G.obj (σ'.obj a) ∧ F.obj (σ.obj b) = G.obj (σ'.obj b) ∧
      HEq (F.map (ar σ a b hab)) (G.map (ar σ' a b hab)) :=
  ⟨Functor.congr_obj h a, Functor.congr_obj h b, Functor.hcongr_hom h (homOfLE hab)⟩

lemma rep_eq {n : ℕ} (G : A ⥤ B) (θ : ⦋n⦌ ⟶ ⦋1⦌) {a₀ a₁ : A} (g : a₀ ⟶ a₁) {b₀ b₁ : B}
    (f : b₀ ⟶ b₁) (h₀ : G.obj a₀ = b₀) (h₁ : G.obj a₁ = b₁) (h : HEq (G.map g) f) :
    (nerve B).map θ.op (ComposableArrows.mk₁ (G.map g)) =
      (nerve B).map θ.op (ComposableArrows.mk₁ f) := by
  rw [mk1_heq _ _ h₀ h₁ h]

include LA in
/-- A graph simplex whose total arrow lifts, lifts. -/
lemma lift_graph {n : ℕ} (G : A ⥤ B) (σ : ComposableArrows B n) (hσ : tl LB σ ≤ 1)
    (h : InIm1 G LA (ar σ 0 (Fin.last n) (Fin.zero_le _))) :
    ∃ τ : ComposableArrows A n, tl LA τ ≤ 1 ∧ τ ⋙ G = σ := by
  obtain ⟨θ, hθ⟩ := fl1_rep LB σ hσ
  obtain ⟨a₀, a₁, g, hg, h₀, h₁, hh⟩ := h
  obtain ⟨τ, hτ, e⟩ := lift_rep LA G θ g hg
  refine ⟨τ, hτ, ?_⟩
  rw [e, rep_eq G θ g _ h₀ h₁ hh, ← hθ]

lemma inIm1_of_len (G : A ⥤ B) (hG : ∀ {x y : A} (f : x ⟶ y), LB.len (G.map f) = LA.len f)
    {b₀ b₁ : B} (f : b₀ ⟶ b₁) (hf : LB.len f ≤ 1) (h : InIm G f) : InIm1 G LA f := by
  obtain ⟨a₀, a₁, g, h₀, h₁, hh⟩ := h
  refine ⟨a₀, a₁, g, ?_, h₀, h₁, hh⟩
  rw [← hG g, LB.len_heq h₀ h₁ hh]
  exact hf

lemma inIm_id (G : A ⥤ B) (hobj : ∀ b : B, ∃ a, G.obj a = b) {b₀ b₁ : B} (f : b₀ ⟶ b₁)
    (h : LB.len f = 0) : InIm G f := by
  obtain ⟨e, he⟩ := LB.eq_id f h
  subst e
  obtain ⟨a, rfl⟩ := hobj b₀
  exact ⟨a, a, 𝟙 a, rfl, rfl, by rw [G.map_id]; exact he.symm⟩

/-- **A pushout of graphs from arrow data.** -/
theorem graph_isPushout (hw : j ⋙ r = i ⋙ s) [Mono (nerveMap i)] [Mono (nerveMap r)]
    (hj : Fl LA 1 ≤ (Fl LV 1).preimage (nerveMap j))
    (hi : Fl LA 1 ≤ (Fl LB 1).preimage (nerveMap i))
    (hr : Fl LV 1 ≤ (Fl LD 1).preimage (nerveMap r))
    (hs : Fl LB 1 ≤ (Fl LD 1).preimage (nerveMap s))
    (hilen : ∀ {x y : A} (f : x ⟶ y), LB.len (i.map f) = LA.len f)
    (hiobj : ∀ b : B, ∃ a, i.obj a = b)
    (Hd : ∀ {d₀ d₁ : D} (e : d₀ ⟶ d₁), LD.len e ≤ 1 → InIm1 r LV e ∨ InIm1 s LB e)
    (He : ∀ {b₀ b₁ : B} (f : b₀ ⟶ b₁), LB.len f ≤ 1 → ∀ {v₀ v₁ : V} (g : v₀ ⟶ v₁),
      r.obj v₀ = s.obj b₀ → r.obj v₁ = s.obj b₁ → HEq (r.map g) (s.map f) → InIm i f)
    (Hf : ∀ {b₀ b₁ b₀' b₁' : B} (f : b₀ ⟶ b₁) (f' : b₀' ⟶ b₁'), LB.len f = 1 → LB.len f' = 1 →
      ¬ InIm i f → ¬ InIm i f' → s.obj b₀ = s.obj b₀' → s.obj b₁ = s.obj b₁' →
      HEq (s.map f) (s.map f') → b₀ = b₀' ∧ b₁ = b₁' ∧ HEq f f')
    (Hf' : ∀ {b₀ b₁ : B} (f : b₀ ⟶ b₁), LB.len f = 1 → ¬ InIm i f → LD.len (s.map f) = 1) :
    IsPushout (res (nerveMap j) _ _ hj) (res (nerveMap i) _ _ hi) (res (nerveMap r) _ _ hr)
      (res (nerveMap s) _ _ hs) := by
  have hw' : nerveMap j ≫ nerveMap r = nerveMap i ≫ nerveMap s := by
    ext n σ
    change σ ⋙ j ⋙ r = σ ⋙ i ⋙ s
    rw [hw]
  have w : res (nerveMap j) _ _ hj ≫ res (nerveMap r) _ _ hr =
      res (nerveMap i) _ _ hi ≫ res (nerveMap s) _ _ hs := by
    rw [← cancel_mono (Fl LD 1).ι, Category.assoc, Category.assoc, res_ι, res_ι, res_ι_assoc,
      res_ι_assoc, hw']
  have hinjI : ∀ n, Function.Injective ((nerveMap i).app n) := fun n =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance n)
  have hinjR : ∀ n, Function.Injective ((nerveMap r).app n) := fun n =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance n)
  refine ContractibleTotalLocalization.isPushout_of_app w fun n => ?_
  obtain ⟨d, rfl⟩ := RigidificationCubeFiltration.simplex_op n
  have hmr : Mono ((res (nerveMap r) _ _ hr).app (op ⦋d⦌)) := by
    have := mono_res_of_mono (nerveMap r) _ _ hr
    exact (NatTrans.mono_iff_mono_app _).1 this _
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨congrArg (fun f => f.app (op ⦋d⦌)) w, ?_, ?_⟩
    · rintro a b ⟨-, h⟩
      exact Subtype.ext (hinjI _ (congrArg Subtype.val h))
    · rintro ⟨σx, hx⟩ ⟨σy, hy⟩ hxy
      have hxy' : σx ⋙ r = σy ⋙ s := congrArg Subtype.val hxy
      obtain ⟨h0, hl, hh⟩ := chain_heq hxy' 0 (Fin.last d) (Fin.zero_le _)
      have hin := He _ hy _ h0 hl hh
      obtain ⟨τ, hτ, e⟩ := lift_graph LA LB i σy hy (inIm1_of_len LA LB i hilen _ hy hin)
      refine ⟨⟨τ, hτ⟩, Subtype.ext (hinjR _ ?_), Subtype.ext e⟩
      change (τ ⋙ j) ⋙ r = σx ⋙ r
      rw [hxy', Functor.assoc, hw, ← Functor.assoc, e]
  · apply Set.eq_univ_of_forall
    rintro ⟨σ, hσ⟩
    rcases Hd _ hσ with h | h
    · obtain ⟨τ, hτ, e⟩ := lift_graph LV LD r σ hσ h
      exact Or.inl ⟨⟨τ, hτ⟩, Subtype.ext e⟩
    · obtain ⟨τ, hτ, e⟩ := lift_graph LB LD s σ hσ h
      exact Or.inr ⟨⟨τ, hτ⟩, Subtype.ext e⟩
  · rintro ⟨σx, hσx⟩ ⟨σy, hσy⟩ hx hy hxy
    have hxy' : σx ⋙ s = σy ⋙ s := congrArg Subtype.val hxy
    have key : ∀ (σ : ComposableArrows B d) (hσ : tl LB σ ≤ 1),
        ⟨σ, hσ⟩ ∉ Set.range ((res (nerveMap i) _ _ hi).app (op ⦋d⦌)) →
        ¬ InIm i (ar σ 0 (Fin.last d) (Fin.zero_le _)) ∧
          LB.len (ar σ 0 (Fin.last d) (Fin.zero_le _)) = 1 := by
      intro σ hσ hn
      have hni : ¬ InIm i (ar σ 0 (Fin.last d) (Fin.zero_le _)) := by
        intro hin
        obtain ⟨τ, hτ, e⟩ := lift_graph LA LB i σ hσ (inIm1_of_len LA LB i hilen _ hσ hin)
        exact hn ⟨⟨τ, hτ⟩, Subtype.ext e⟩
      refine ⟨hni, ?_⟩
      rcases Nat.lt_or_ge (LB.len (ar σ 0 (Fin.last d) (Fin.zero_le _))) 1 with h | h
      · exact absurd (inIm_id LB i hiobj _ (by omega)) hni
      · have : tl LB σ ≤ 1 := hσ
        unfold tl at this
        omega
    obtain ⟨nx, lx⟩ := key σx hσx hx
    obtain ⟨ny, ly⟩ := key σy hσy hy
    obtain ⟨h0, hl, hh⟩ := chain_heq hxy' 0 (Fin.last d) (Fin.zero_le _)
    obtain ⟨e0, el, ef⟩ := Hf _ _ lx ly nx ny h0 hl hh
    refine Subtype.ext (chain_ext LB e0 el ef fun k => ?_)
    have ix := len_init LB LD s σx hσx ((Hf' _ lx nx).trans lx.symm) k
    have iy := len_init LB LD s σy hσy ((Hf' _ ly ny).trans ly.symm) k
    obtain ⟨k0, kl, kh⟩ := chain_heq hxy' 0 k (Fin.zero_le _)
    rw [← ix, ← iy]
    exact LD.len_heq k0 kl kh

end PO

end StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout
