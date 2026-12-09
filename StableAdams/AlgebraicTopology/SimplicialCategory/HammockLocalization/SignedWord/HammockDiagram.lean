module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ZigzagShape
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Signed-word hammock diagrams

For a relative category `(C, W)` (a category
with a wide multiplicative subcategory `W`), objects `x, y` and a signed word `s` (`SWord`):

* `Ham W s x y` (`Z_s(C,W;x,y)`): the width-zero signed hammocks of exactly the word `s` from
  `x` to `y`: a prefunctor `G` from the zigzag quiver `Vtx s` to `C` (one object per vertex, one
  column per position, forward `+` columns arbitrary, backward `-` columns in `W`), with
  `G 0 = x`, `G n = y`; identity columns are allowed;
* `HamHom A B`: the width-one commuting hammocks: downward vertical arrows in `W` at every
  vertex, identities at the two endpoints, all column squares commuting; composition is
  composition of the vertical arrows (`instance : Category (Ham W s x y)`);
* `wordMap α : Ham W s x y ⥤ Ham W t x y` for a word map `α : s → t`: each nonempty fiber of
  columns is composed in its sign direction, an empty fiber gives an identity column; `hamFunctor`
  (`wordMap_id`, `wordMap_comp`); `A W x y = hamFunctor ⋙ nerve : Π ⥤ sSet` (`A_s = N Z_s`);
* `IsProper P` for `P : Π ⥤ sSet`: injections induce monomorphisms and images of two injections
  with a common target intersect in the image of the injection of the intersection
  (`subword`, `subwordIncl`);
* `relMap F hF` for a relative functor: applied entrywise, functorial (`relMap_id`, `relMap_comp`)
  and commuting with the word maps (`wordMap_relMap`);
* `degHam`, `degA`: for a simplicial category `C` with constant object set and degreewise
  marked subcategories `U q ⊆ C_q` preserved by all operators (`DegMarking`), the same
  categories in every degree `q` with simplex operators applied entrywise; `degA U s x y` is the
  resulting bisimplicial set `q ↦ N Z_s(C_q, U_q; x, y)` (the width `p` is the nerve direction),
  functorial in the word (`degAWord`).

No weak-invariance or colimit claim is made.
-/

open CategoryTheory Opposite Simplicial

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

/-! ### Generators and paths -/

lemma gen_dir (w : SWord) {i j : Vtx w} (e : i ⟶ j) :
    (w.s (show Gen w i j from e).p = true ∧ (i : Fin _).val = (show Gen w i j from e).p.val ∧
        (j : Fin _).val = (show Gen w i j from e).p.val + 1) ∨
      (w.s (show Gen w i j from e).p = false ∧
        (i : Fin _).val = (show Gen w i j from e).p.val + 1 ∧
        (j : Fin _).val = (show Gen w i j from e).p.val) := by
  obtain ⟨q, hq⟩ := e
  rcases hq with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
  · exact Or.inl ⟨hs, rfl, rfl⟩
  · exact Or.inr ⟨hs, rfl, rfl⟩

/-- The sign of a generator. -/
def sign {w : SWord} {i j : Vtx w} (e : i ⟶ j) : Bool := w.s (show Gen w i j from e).p

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- Every path going (weakly) backward consists of backward generators, so it is sent into `W`
by a prefunctor sending backward generators into `W`. -/
lemma lift_mem_of_bwd [W.IsMultiplicative] {w : SWord} (G : Vtx w ⥤q C)
    (hG : ∀ {i j : Vtx w} (e : i ⟶ j), sign e = false → W (G.map e)) :
    ∀ {i j : Vtx w} (q : Quiver.Path i j), (j : Fin _).val ≤ (i : Fin _).val →
      W ((Paths.lift G).map q)
  | _, _, .nil, _ => by rw [Paths.lift_nil]; exact W.id_mem _
  | i, j, .cons (b := z) q e, h => by
    have hz := rel_of_path w q
    rw [Paths.lift_cons]
    unfold Rel at hz
    rcases gen_dir w e with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
    · exfalso
      rcases hz with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · omega
      · have := a2 (show Gen w z j from e).p (by omega) (by omega)
        rw [hs] at this; exact Bool.false_ne_true this.symm
    · have hzi : (z : Fin _).val ≤ (i : Fin _).val := by
        rcases hz with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · by_contra hc
          have := a2 (show Gen w z j from e).p (by omega) (by omega)
          rw [hs] at this; exact Bool.false_ne_true this
        · exact a1
      exact W.comp_mem _ _ (lift_mem_of_bwd G hG q hzi) (hG e hs)

/-! ### The categories `Z_s(C, W; x, y)` -/

/-- **A width-zero signed hammock of the word `s` from `x` to `y`.** -/
@[ext]
structure Ham (w : SWord) (x y : C) where
  /-- The objects and columns. -/
  G : Vtx w ⥤q C
  /-- The source is `x`. -/
  src : G.obj (toV 0) = x
  /-- The target is `y`. -/
  tgt : G.obj (toV (Fin.last w.n)) = y
  /-- Backward columns lie in `W`. -/
  bwd : ∀ {i j : Vtx w} (e : i ⟶ j), sign e = false → W (G.map e)

variable {W}

/-- **A width-one commuting hammock**: vertical arrows in `W`, identities at the endpoints. -/
@[ext]
structure HamHom {w : SWord} {x y : C} (A B : Ham W w x y) where
  /-- The vertical arrows (pointing down). -/
  v : ∀ i : Vtx w, A.G.obj i ⟶ B.G.obj i
  /-- They lie in `W`. -/
  mem : ∀ i, W (v i)
  /-- All column squares commute. -/
  nat : ∀ {i j : Vtx w} (e : i ⟶ j), A.G.map e ≫ v j = v i ≫ B.G.map e
  /-- Identity at the source. -/
  src : v (toV 0) = eqToHom (A.src.trans B.src.symm)
  /-- Identity at the target. -/
  tgt : v (toV (Fin.last w.n)) = eqToHom (A.tgt.trans B.tgt.symm)

variable [W.IsMultiplicative] {w : SWord} {x y : C}

instance : Category (Ham W w x y) where
  Hom A B := HamHom A B
  id A := ⟨fun i => 𝟙 _, fun _ => W.id_mem _, fun _ => by simp, by simp, by simp⟩
  comp f g := ⟨fun i => f.v i ≫ g.v i, fun i => W.comp_mem _ _ (f.mem i) (g.mem i),
    fun e => by rw [reassoc_of% f.nat e, g.nat e, Category.assoc],
    by rw [f.src, g.src, eqToHom_trans], by rw [f.tgt, g.tgt, eqToHom_trans]⟩
  id_comp f := HamHom.ext (funext fun _ => Category.id_comp _)
  comp_id f := HamHom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := HamHom.ext (funext fun _ => Category.assoc _ _ _)

@[simp] lemma id_v (A : Ham W w x y) (i : Vtx w) : (𝟙 A : HamHom A A).v i = 𝟙 _ := rfl
@[simp] lemma comp_v {A B D : Ham W w x y} (f : A ⟶ B) (g : B ⟶ D) (i : Vtx w) :
    (f ≫ g : HamHom A D).v i = (f : HamHom A B).v i ≫ (g : HamHom B D).v i := rfl

@[ext] lemma hom_ext {A B : Ham W w x y} {f g : A ⟶ B}
    (h : ∀ i, (f : HamHom A B).v i = (g : HamHom A B).v i) : f = g :=
  HamHom.ext (funext h)

lemma eqToHom_v {A B : Ham W w x y} (h : A = B) (i : Vtx w) :
    (eqToHom h : HamHom A B).v i = eqToHom (by rw [h]) := by
  subst h; rfl

lemma v_congr {A B : Ham W w x y} (f : A ⟶ B) {i i' : Vtx w} (h : i = i') :
    (f : HamHom A B).v i = eqToHom (congrArg A.G.obj h) ≫ (f : HamHom A B).v i' ≫
      eqToHom (congrArg B.G.obj h.symm) := by
  subst h; simp

omit [W.IsMultiplicative] in
/-- Naturality of the vertical arrows along every path. -/
lemma HamHom.nat_path {A B : Ham W w x y} (f : HamHom A B) :
    ∀ {i j : Vtx w} (q : Quiver.Path i j),
      (Paths.lift A.G).map q ≫ f.v j = f.v i ≫ (Paths.lift B.G).map q
  | _, _, .nil => (Category.id_comp _).trans (Category.comp_id _).symm
  | _, _, .cons q e =>
    (Category.assoc _ _ _).trans ((congrArg _ (f.nat e)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (f.nat_path q)).trans (Category.assoc _ _ _))))

/-! ### Maps of words -/

lemma vmap_mono {a b : SWordCat} (α : a ⟶ b) {k l : Fin (b.n + 1)} (h : k.val ≤ l.val) :
    (vmap α k).val ≤ (vmap α l).val := by
  rw [vmap_val, vmap_val]
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  omega

lemma lift_of_toPrefunctor {V : Type*} [Quiver V] {D : Type*} [Category D] (F : Paths V ⥤ D) :
    Paths.lift (Paths.of V ⋙q F.toPrefunctor) = F :=
  (Paths.lift_unique _ F rfl).symm

variable (W) in
/-- **A map of words acts on hammocks**: the column at a position `j` of `t` is the composite of
the columns of the fiber `α⁻¹(j)` in their (common) sign direction, an identity for an empty
fiber. -/
noncomputable def wordMap {a b : SWordCat} (α : a ⟶ b) (x y : C) : Ham W a x y ⥤ Ham W b x y where
  obj A :=
    { G := Paths.of (Vtx b) ⋙q (shapeMap α ⋙ Paths.lift A.G).toPrefunctor
      src := by
        change A.G.obj (toV (vmap α 0)) = x
        rw [vmap_zero]; exact A.src
      tgt := by
        change A.G.obj (toV (vmap α (Fin.last b.n))) = y
        rw [vmap_last]; exact A.tgt
      bwd := fun {i j} e he => by
        refine lift_mem_of_bwd W A.G A.bwd _ (vmap_mono α ?_)
        rcases gen_dir b e with ⟨hs, h3, h4⟩ | ⟨hs, h3, h4⟩
        · exact absurd (he.symm.trans hs) Bool.false_ne_true
        · show (j : Fin _).val ≤ (i : Fin _).val
          omega }
  map {A B} f :=
    { v := fun k => (f : HamHom A B).v (toV (vmap α k))
      mem := fun _ => (f : HamHom A B).mem _
      nat := fun e => (f : HamHom A B).nat_path _
      src := by
        refine (v_congr f (show toV (vmap α (toV 0)) = toV (0 : Fin (a.n + 1)) from
          vmap_zero α)).trans ?_
        rw [f.src]; simp; rfl
      tgt := by
        refine (v_congr f (show toV (vmap α (toV (Fin.last b.n))) = toV (Fin.last a.n) from
          vmap_last α)).trans ?_
        rw [f.tgt]; simp; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (W)

theorem wordMap_id (a : SWordCat) (x y : C) : wordMap W (𝟙 a) x y = 𝟭 _ := by
  fapply CategoryTheory.Functor.ext
  · intro A
    apply Ham.ext
    change Paths.of (Vtx a) ⋙q (shapeMap (𝟙 a) ⋙ Paths.lift A.G).toPrefunctor = A.G
    rw [shapeMap_id, Functor.id_comp]
    exact Paths.lift_spec A.G
  · intro A B f
    ext i
    rw [comp_v, comp_v, eqToHom_v, eqToHom_v]
    change (f : HamHom A B).v (toV (vmap (𝟙 a) i)) = _
    rw [v_congr f (show toV (vmap (𝟙 a) i) = i from vmap_id a i)]
    rfl

theorem wordMap_comp {a b c : SWordCat} (α : a ⟶ b) (β : b ⟶ c) (x y : C) :
    wordMap W (α ≫ β) x y = wordMap W α x y ⋙ wordMap W β x y := by
  fapply CategoryTheory.Functor.ext
  · intro A
    apply Ham.ext
    change Paths.of (Vtx c) ⋙q (shapeMap (α ≫ β) ⋙ Paths.lift A.G).toPrefunctor =
      Paths.of (Vtx c) ⋙q (shapeMap β ⋙
        Paths.lift (Paths.of (Vtx b) ⋙q (shapeMap α ⋙ Paths.lift A.G).toPrefunctor)).toPrefunctor
    rw [lift_of_toPrefunctor, shapeMap_comp]
    rfl
  · intro A B f
    ext i
    rw [comp_v, comp_v, eqToHom_v, eqToHom_v]
    change (f : HamHom A B).v (toV (vmap (α ≫ β) i)) = _ ≫ (f : HamHom A B).v
      (toV (vmap α (vmap β i))) ≫ _
    rw [v_congr f (show toV (vmap (α ≫ β) i) = toV (vmap α (vmap β i)) from vmap_comp α β i)]
    rfl

/-- **`s ↦ Z_s(C, W; x, y)`**, a functor `Π ⥤ Cat`. -/
noncomputable def hamFunctor (x y : C) : SWordCat ⥤ Cat.{v, max u v} where
  obj a := Cat.of (Ham W a x y)
  map α := (wordMap W α x y).toCatHom
  map_id a := by rw [wordMap_id]; rfl
  map_comp α β := by rw [wordMap_comp]; rfl

/-- **`A_s = N Z_s(C, W; x, y)`**, a diagram `Π ⥤ sSet`. -/
noncomputable def A (x y : C) : SWordCat ⥤ SSet.{max u v} := hamFunctor W x y ⋙ nerveFunctor

lemma A_obj (x y : C) (a : SWordCat) : (A W x y).obj a = nerve (Ham W a x y) := rfl

lemma A_map (x y : C) {a b : SWordCat} (α : a ⟶ b) :
    (A W x y).map α = nerveMap (wordMap W α x y) := rfl

/-! ### Proper diagrams -/

/-- The subword of `t` on a set `S` of positions, in order. -/
def subword (b : SWord) (S : Finset (Fin b.n)) : SWord :=
  ⟨S.card, fun p => b.s (S.orderEmbOfFin rfl p)⟩

/-- Its inclusion `subword t S → t`. -/
def subwordIncl (b : SWordCat) (S : Finset (Fin b.n)) : (subword b S : SWordCat) ⟶ b :=
  ⟨S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).monotone, fun _ => rfl⟩

lemma subwordIncl_injective (b : SWordCat) (S : Finset (Fin b.n)) :
    Function.Injective (subwordIncl b S).f :=
  (S.orderEmbOfFin rfl).injective

lemma range_subwordIncl (b : SWordCat) (S : Finset (Fin b.n)) :
    Set.range (subwordIncl b S).f = S := by
  change Set.range (S.orderEmbOfFin rfl) = _
  exact Finset.range_orderEmbOfFin S rfl

/-- **A proper diagram** `P : Π ⥤ sSet`: every injection induces a monomorphism, and for two
injections with a common target the intersection of their images is the image of the injection
of the intersection of their position sets. -/
def IsProper (P : SWordCat ⥤ SSet.{u'}) : Prop :=
  (∀ {a b : SWordCat} (α : a ⟶ b), Function.Injective α.f → Mono (P.map α)) ∧
  (∀ {a₁ a₂ b : SWordCat} (α₁ : a₁ ⟶ b) (α₂ : a₂ ⟶ b), Function.Injective α₁.f →
    Function.Injective α₂.f → ∀ q : SimplexCategoryᵒᵖ,
      Set.range ((P.map α₁).app q) ∩ Set.range ((P.map α₂).app q) =
        Set.range ((P.map (subwordIncl b
          (Finset.univ.image α₁.f ∩ Finset.univ.image α₂.f))).app q))

/-! ### Relative functors act entrywise -/

variable {W}

lemma lift_comp_prefunctor {V : Type*} [Quiver V] {D : Type u'} [Category.{v'} D]
    (G : V ⥤q C) (F : C ⥤ D) : Paths.lift (G ⋙q F.toPrefunctor) = Paths.lift G ⋙ F := by
  refine (Paths.lift_unique _ _ ?_).symm
  change (Paths.of V ⋙q (Paths.lift G).toPrefunctor) ⋙q F.toPrefunctor = _
  rw [Paths.lift_spec]

variable {D : Type u'} [Category.{v'} D] (V : MorphismProperty D) [V.IsMultiplicative]

/-- **A relative functor acts on hammocks entrywise.** -/
@[simps]
def relMap (F : C ⥤ D) (hF : W ≤ V.inverseImage F) (w : SWord) (x y : C) :
    Ham W w x y ⥤ Ham V w (F.obj x) (F.obj y) where
  obj A :=
    { G := A.G ⋙q F.toPrefunctor
      src := congrArg F.obj A.src
      tgt := congrArg F.obj A.tgt
      bwd := fun e he => hF _ (A.bwd e he) }
  map {A B} f :=
    { v := fun i => F.map ((f : HamHom A B).v i)
      mem := fun i => hF _ ((f : HamHom A B).mem i)
      nat := fun e => by
        change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
        rw [← F.map_comp, ← F.map_comp, (f : HamHom A B).nat e]
      src := by rw [(f : HamHom A B).src, eqToHom_map]; rfl
      tgt := by rw [(f : HamHom A B).tgt, eqToHom_map]; rfl }
  map_id _ := by ext; exact F.map_id _
  map_comp _ _ := by ext; exact F.map_comp _ _

theorem relMap_id (w : SWord) (x y : C) : relMap W (𝟭 C) (fun _ _ _ h => h) w x y = 𝟭 _ := rfl

theorem relMap_comp {E : Type u'} [Category.{v'} E] (V' : MorphismProperty E)
    [V'.IsMultiplicative] (F : C ⥤ D) (F' : D ⥤ E) (hF : W ≤ V.inverseImage F)
    (hF' : V ≤ V'.inverseImage F') (w : SWord) (x y : C) :
    relMap V' (F ⋙ F') (fun _ _ f h => hF' _ (hF f h)) w x y =
      relMap V F hF w x y ⋙ relMap V' F' hF' w (F.obj x) (F.obj y) := rfl

theorem relMap_congr {F F' : C ⥤ D} (h : F = F') (hF : W ≤ V.inverseImage F)
    (hF' : W ≤ V.inverseImage F') (w : SWord) (x y : C) :
    HEq (relMap V F hF w x y) (relMap V F' hF' w x y) := by
  subst h; rfl

/-- **Word maps commute with relative functors.** -/
theorem wordMap_relMap (F : C ⥤ D) (hF : W ≤ V.inverseImage F) {a b : SWordCat} (α : a ⟶ b)
    (x y : C) :
    wordMap W α x y ⋙ relMap V F hF b x y = relMap V F hF a x y ⋙ wordMap V α (F.obj x) (F.obj y) := by
  fapply CategoryTheory.Functor.ext
  · intro A
    apply Ham.ext
    change (Paths.of (Vtx b) ⋙q (shapeMap α ⋙ Paths.lift A.G).toPrefunctor) ⋙q F.toPrefunctor =
      Paths.of (Vtx b) ⋙q (shapeMap α ⋙ Paths.lift (A.G ⋙q F.toPrefunctor)).toPrefunctor
    rw [lift_comp_prefunctor]
    rfl
  · intro A B f
    ext i
    rw [comp_v, comp_v, eqToHom_v, eqToHom_v]
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Simplicial relative categories: the same categories in every degree -/

section Degreewise

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

variable (C) in
/-- Degreewise marked subcategories `U_q ⊆ C_q` of a simplicial category `C` (with constant
object set), preserved by every simplex operator: a simplicial relative category. -/
structure DegMarking [SimplicialCategory C] where
  /-- The marked arrows in degree `q`. -/
  U : ∀ q : ℕ, MorphismProperty (Deg C q)
  /-- Each is a wide subcategory. -/
  mult : ∀ q, (U q).IsMultiplicative
  /-- Every simplex operator is a relative functor. -/
  compat : ∀ {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q),
    U q ≤ (U p).inverseImage (opF θ)

attribute [instance] DegMarking.mult

variable [SimplicialCategory C] (M : DegMarking C)

/-- **`q ↦ Z_s(C_q, U_q; x, y)`**, simplex operators applied entrywise. -/
noncomputable def degHam (w : SWord) (x y : C) : SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj q := Cat.of (Ham (M.U q.unop.len) w (toDeg q.unop.len x) (toDeg q.unop.len y))
  map {q q'} θ := (relMap (M.U q'.unop.len) (opF θ.unop) (M.compat θ.unop) w
    (toDeg q.unop.len x) (toDeg q.unop.len y)).toCatHom
  map_id q := by
    have := relMap_congr (M.U q.unop.len) (opF_id (C := C) q.unop.len) (M.compat (𝟙 _))
      (fun _ _ _ h => h) w (toDeg q.unop.len x) (toDeg q.unop.len y)
    exact congrArg Functor.toCatHom (eq_of_heq this)
  map_comp {q q' q''} θ θ' := by
    have := relMap_congr (M.U q''.unop.len) (opF_comp (C := C) θ'.unop θ.unop)
      (M.compat (θ'.unop ≫ θ.unop))
      (fun _ _ f h => M.compat θ'.unop _ (M.compat θ.unop f h)) w
      (toDeg q.unop.len x) (toDeg q.unop.len y)
    exact congrArg Functor.toCatHom (eq_of_heq this)

/-- **The bisimplicial set `A_s(C, U; x, y)`**: `q ↦ N Z_s(C_q, U_q; x, y)`; the nerve direction
is the independent width variable `p`. -/
noncomputable def degA (w : SWord) (x y : C) : SimplexCategoryᵒᵖ ⥤ SSet.{max u v} :=
  degHam M w x y ⋙ nerveFunctor

/-- A map of words gives a map of the bisimplicial sets (entrywise in every degree). -/
noncomputable def degAWord {a b : SWordCat} (α : a ⟶ b) (x y : C) : degA M a x y ⟶ degA M b x y where
  app q := nerveMap (wordMap (M.U q.unop.len) α (toDeg q.unop.len x) (toDeg q.unop.len y))
  naturality {q q'} θ := by
    have := wordMap_relMap (M.U q'.unop.len) (opF θ.unop) (M.compat θ.unop) α
      (toDeg q.unop.len x) (toDeg q.unop.len y)
    exact (congrArg nerveMap this).symm

/-- **The diagram `Π ⥤ (bisimplicial sets)`** of the degreewise hammocks. -/
noncomputable def degAFunctor (x y : C) : SWordCat ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{max u v}) where
  obj a := degA M a x y
  map α := degAWord M α x y
  map_id a := by
    refine NatTrans.ext (funext fun q => ?_)
    change nerveMap (wordMap (M.U q.unop.len) (𝟙 a) (toDeg q.unop.len x) (toDeg q.unop.len y)) = 𝟙 _
    rw [wordMap_id]; rfl
  map_comp α β := by
    refine NatTrans.ext (funext fun q => ?_)
    change nerveMap (wordMap (M.U q.unop.len) (α ≫ β) (toDeg q.unop.len x) (toDeg q.unop.len y)) =
      nerveMap (wordMap _ α _ _) ≫ nerveMap (wordMap _ β _ _)
    rw [wordMap_comp]; rfl

end Degreewise

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
