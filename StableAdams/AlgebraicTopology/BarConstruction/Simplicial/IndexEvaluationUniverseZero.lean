module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Evaluation of the simplicial-index bar

For a simplicial set `L`, regarded
as a set-valued functor on `Δᵒᵖ`, `𝖻(Δᵒᵖ, L) = Bar.real (Bar.discrete L)` has `p`-simplices the
chains `σ : [n₀] ← ⋯ ← [n_p]` in `Δᵒᵖ` together with `x₀ ∈ L_{n₀}`.

* `β σ : [p] → [n₀]`, `β(i) = α_{0i}(0)`, monotone; `ev L : 𝖻(Δᵒᵖ, L) ⟶ L`,
  `(σ, x₀) ↦ β^* x₀` (`ev_app`), natural in `L` (`ev_naturality`);
* `ev_weak`: `ev L` is a weak equivalence, by the bisimplicial set
  `E_{p,q} = ∐_{(σ, x₀)} Hom_Δ([q], [n_p])` (here the nerves of the categories `Pres L q` of
  presentations), its two augmentations (levelwise contractions; diagonal invariance), and the
  explicit flag-cut homotopy between `ev ∘ a₁` and `a₂` (vertex maps `a(i) = α_{0i}(0) ≤
  b(i) = α_{0p} θ(i)`).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv

variable (L : SSet.{0})

/-- `𝖻(Δᵒᵖ, L)`. -/
abbrev B : SSet.{0} := Bar.real (Bar.discrete L)

/-- The arrow `α_{ij} : [n_j] → [n_i]` of a chain in `Δᵒᵖ`. -/
abbrev α {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) (i j : Fin (p + 1)) (h : i ≤ j) :
    (σ.obj j).unop ⟶ (σ.obj i).unop :=
  (σ.map (homOfLE h)).unop

lemma α_comp {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) {i j k : Fin (p + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) :
    α σ j k hjk ≫ α σ i j hij = α σ i k (hij.trans hjk) := by
  rw [α, α, α, ← unop_comp, ← σ.map_comp]
  rfl

lemma α_id {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) (i : Fin (p + 1)) :
    α σ i i le_rfl = 𝟙 _ := by
  rw [α, show homOfLE (le_refl i) = 𝟙 i from rfl, σ.map_id]; rfl

lemma α_apply_comp {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) {i j k : Fin (p + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (z : Fin ((σ.obj k).unop.len + 1)) :
    (α σ i k (hij.trans hjk)).toOrderHom z = (α σ i j hij).toOrderHom ((α σ j k hjk).toOrderHom z) := by
  rw [← α_comp σ hij hjk]; rfl

/-- `β σ : [p] → [n₀]`, `β(i) = α_{0i}(0)`. -/
def β {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) :
    SimplexCategory.mk p ⟶ (σ.obj 0).unop :=
  SimplexCategory.Hom.mk
    { toFun := fun i => (α σ 0 i (Fin.zero_le i)).toOrderHom 0
      monotone' := fun i j h => by
        dsimp only
        rw [α_apply_comp σ (Fin.zero_le i) h]
        exact (α σ 0 i _).toOrderHom.monotone (Fin.zero_le _) }

lemma β_apply {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) (i : Fin (p + 1)) :
    (β σ).toOrderHom i = (α σ 0 i (Fin.zero_le i)).toOrderHom 0 := rfl

/-- The restricted chain `θ^* σ`. -/
abbrev res {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (σ : ComposableArrows SimplexCategoryᵒᵖ p) : ComposableArrows SimplexCategoryᵒᵖ p' :=
  (SimplexCategory.toCat.map θ).toFunctor ⋙ σ

lemma res_α {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (σ : ComposableArrows SimplexCategoryᵒᵖ p) (i j : Fin (p' + 1)) (h : i ≤ j) :
    α (res θ σ) i j h = α σ (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) := rfl

/-- `β(θ^* σ) ≫ α_{0, θ 0} = θ ≫ β σ`. -/
lemma β_res {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (σ : ComposableArrows SimplexCategoryᵒᵖ p) :
    β (res θ σ) ≫ α σ 0 (θ.toOrderHom 0) (Fin.zero_le _) = θ ≫ β σ := by
  ext i : 3
  exact congrArg (fun f => SimplexCategory.Hom.toOrderHom f (0 : Fin _))
    (α_comp σ (Fin.zero_le (θ.toOrderHom 0)) (θ.toOrderHom.monotone (Fin.zero_le i)))

/-! ### Presentations -/

/-- An object `([n], y ∈ L_n, θ : [q] → [n])` of the category of presentations at level `q`. -/
structure Pres (q : SimplexCategory) where
  /-- the simplex index -/
  c : SimplexCategoryᵒᵖ
  /-- the simplex -/
  y : L.obj c
  /-- the presenting map -/
  θ : q ⟶ c.unop

variable {L}

/-- A morphism of presentations. -/
@[ext]
structure PresHom {q : SimplexCategory} (a b : Pres L q) where
  /-- the arrow of `Δᵒᵖ` -/
  f : a.c ⟶ b.c
  hy : L.map f a.y = b.y
  hθ : b.θ ≫ f.unop = a.θ

instance (q : SimplexCategory) : Category (Pres L q) where
  Hom := PresHom
  id a := ⟨𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.f ≫ g.f, by rw [Functor.map_comp_apply, f.hy, g.hy],
    by rw [unop_comp, ← Category.assoc, g.hθ, f.hθ]⟩
  id_comp _ := PresHom.ext (Category.id_comp _)
  comp_id _ := PresHom.ext (Category.comp_id _)
  assoc _ _ _ := PresHom.ext (Category.assoc _ _ _)

@[simp] lemma id_f {q : SimplexCategory} (a : Pres L q) : (𝟙 a : PresHom a a).f = 𝟙 _ := rfl
@[simp] lemma comp_f {q : SimplexCategory} {a b d : Pres L q} (f : a ⟶ b) (g : b ⟶ d) :
    (f ≫ g : PresHom a d).f = (f : PresHom a b).f ≫ (g : PresHom b d).f := rfl

@[ext] lemma hom_ext {q : SimplexCategory} {a b : Pres L q} {f g : a ⟶ b}
    (h : (f : PresHom a b).f = (g : PresHom a b).f) : f = g := PresHom.ext h

lemma eqToHom_f {q : SimplexCategory} {a b : Pres L q} (h : a = b) :
    (eqToHom h : PresHom a b).f = eqToHom (congrArg Pres.c h) := by
  subst h; rfl

lemma eqToHom_sandwich {x y : SimplexCategoryᵒᵖ} (h : x = x) (h' : y = y) (g : x ⟶ y) :
    g = eqToHom h ≫ g ≫ eqToHom h' := by simp

/-- Restriction of presentations along `θ' : [q'] → [q]`. -/
@[simps]
def resP {q q' : SimplexCategory} (θ' : q' ⟶ q) : Pres L q ⥤ Pres L q' where
  obj a := ⟨a.c, a.y, θ' ≫ a.θ⟩
  map f := ⟨(f : PresHom _ _).f, f.hy, by rw [Category.assoc, f.hθ]⟩

lemma resP_id (q : SimplexCategory) : resP (L := L) (𝟙 q) = 𝟭 (Pres L q) := by
  refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b f => ?_)
  · cases a; simp [resP]
  · apply hom_ext
    simp only [comp_f, eqToHom_f]
    exact eqToHom_sandwich rfl rfl _

lemma resP_comp {q q' q'' : SimplexCategory} (θ' : q' ⟶ q) (θ'' : q'' ⟶ q') :
    resP (L := L) θ' ⋙ resP θ'' = resP (θ'' ≫ θ') := by
  refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b f => ?_)
  · simp [resP]
  · apply hom_ext
    simp only [comp_f, eqToHom_f]
    exact eqToHom_sandwich rfl rfl _

/-- The forgetful functor to `Δᵒᵖ`. -/
def forgetP (q : SimplexCategory) : Pres L q ⥤ SimplexCategoryᵒᵖ where
  obj a := a.c
  map f := (f : PresHom _ _).f

variable (L)

/-- **The bisimplicial set** `E_{p,q}`: chains of length `p` of presentations at level `q`. -/
def E : Bisimplicial.BisSet.{0} where
  obj p :=
    { obj := fun q => ComposableArrows (Pres L q.unop) p.unop.len
      map := fun θ' => TypeCat.ofHom fun c => c ⋙ resP θ'.unop
      map_id := fun q => by
        ext c
        change c ⋙ resP (𝟙 q.unop) = c
        rw [resP_id]; rfl
      map_comp := fun θ' θ'' => by
        ext c
        change c ⋙ resP (θ''.unop ≫ θ'.unop) = (c ⋙ resP θ'.unop) ⋙ resP θ''.unop
        rw [Functor.assoc, resP_comp] }
  map θ :=
    { app := fun q => TypeCat.ofHom fun c => (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c
      naturality := fun _ _ _ => by ext; rfl }
  map_id p := by
    ext q c
    change (SimplexCategory.toCat.map (𝟙 p.unop)).toFunctor ⋙ c = c
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp θ θ' := by
    ext q c
    change (SimplexCategory.toCat.map (θ'.unop ≫ θ.unop)).toFunctor ⋙ c =
      (SimplexCategory.toCat.map θ'.unop).toFunctor ⋙ (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- The constant bisimplicial set on `L` (inner direction). -/
abbrev cL : Bisimplicial.BisSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj L

lemma last_eval {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p)
    (i : Fin (p + 1)) :
    L.map (c.obj (Fin.last p)).θ.op (c.obj (Fin.last p)).y = L.map (c.obj i).θ.op (c.obj i).y := by
  have h := c.map (homOfLE (Fin.le_last i))
  rw [← h.hy, ← Functor.map_comp_apply, ← Quiver.Hom.op_unop h.f, ← op_comp, h.hθ]

/-- **The second augmentation** `a₂ : E ⟶ cL`, `c ↦ θ_p^* y_p`. -/
def a₂ : E L ⟶ cL L where
  app p :=
    { app := fun q => TypeCat.ofHom fun c =>
        L.map (c.obj (Fin.last _)).θ.op (c.obj (Fin.last _)).y
      naturality := fun q q' θ' => by
        ext c
        change L.map (θ'.unop ≫ (c.obj (Fin.last _)).θ).op (c.obj (Fin.last _)).y =
          L.map θ' (L.map (c.obj (Fin.last _)).θ.op (c.obj (Fin.last _)).y)
        rw [op_comp, Functor.map_comp_apply]
        rfl }
  naturality {p p'} θ := by
    ext q c
    change L.map (c.obj (θ.unop.toOrderHom (Fin.last _))).θ.op
        (c.obj (θ.unop.toOrderHom (Fin.last _))).y =
      L.map (c.obj (Fin.last _)).θ.op (c.obj (Fin.last _)).y
    exact (last_eval L c _).symm

/-! ### Lifting chains -/

variable {L}

lemma Pres.ext' {q : SimplexCategory} {a b : Pres L q} (hc : a.c = b.c) (hy : HEq a.y b.y)
    (hθ : HEq a.θ b.θ) : a = b := by
  cases a; cases b; cases hc; cases hy; cases hθ; rfl

/-- The chain of presentations over `σ` with first simplex `x` and last presenting map `t`. -/
def liftChain {q : SimplexCategory} {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p)
    (x : L.obj (σ.obj 0)) (t : q ⟶ (σ.obj (Fin.last p)).unop) : ComposableArrows (Pres L q) p where
  obj i := ⟨σ.obj i, L.map (α σ 0 i (Fin.zero_le i)).op x, t ≫ α σ i (Fin.last p) (Fin.le_last i)⟩
  map {i j} h :=
    ⟨σ.map h, by
      change L.map (σ.map h) (L.map (σ.map (homOfLE (Fin.zero_le i))) x) =
        L.map (σ.map (homOfLE (Fin.zero_le j))) x
      rw [← Functor.map_comp_apply, ← σ.map_comp]
      rfl, by
      rw [Category.assoc]
      congr 1
      rw [show (σ.map h).unop = α σ i j (leOfHom h) from rfl, α_comp]⟩
  map_id i := hom_ext (σ.map_id i)
  map_comp f g := hom_ext (σ.map_comp f g)

lemma liftChain_forget {q : SimplexCategory} {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p)
    (x : L.obj (σ.obj 0)) (t : q ⟶ (σ.obj (Fin.last p)).unop) :
    liftChain σ x t ⋙ forgetP q = σ := rfl

/-- The underlying chain of `Δᵒᵖ`. -/
abbrev under {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p) :
    ComposableArrows SimplexCategoryᵒᵖ p := c ⋙ forgetP q

/-- The first simplex. -/
abbrev y0 {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p) :
    L.obj ((under c).obj 0) := (c.obj 0).y

/-- The last presenting map. -/
abbrev θl {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p) :
    q ⟶ ((under c).obj (Fin.last p)).unop := (c.obj (Fin.last p)).θ

/-- **Every chain of presentations is lifted from its underlying chain.** -/
lemma lift_eta {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p) :
    liftChain (under c) (y0 c) (θl c) = c := by
  refine CategoryTheory.Functor.ext (fun i => Pres.ext' rfl (heq_of_eq ?_) (heq_of_eq ?_))
    (fun i j h => ?_)
  · exact (c.map (homOfLE (Fin.zero_le i))).hy
  · exact (c.map (homOfLE (Fin.le_last i))).hθ
  · apply hom_ext
    simp only [comp_f, eqToHom_f]
    exact eqToHom_sandwich rfl rfl _

lemma liftChain_resP {q q' : SimplexCategory} (θ' : q' ⟶ q) {p : ℕ}
    (σ : ComposableArrows SimplexCategoryᵒᵖ p) (x : L.obj (σ.obj 0))
    (t : q ⟶ (σ.obj (Fin.last p)).unop) :
    liftChain σ x t ⋙ resP θ' = liftChain σ x (θ' ≫ t) := by
  refine CategoryTheory.Functor.ext (fun i => Pres.ext' rfl HEq.rfl (heq_of_eq ?_))
    (fun i j h => ?_)
  · exact (Category.assoc _ _ _).symm
  · apply hom_ext
    simp only [comp_f, eqToHom_f]
    exact eqToHom_sandwich rfl rfl _

/-! ### The first augmentation is levelwise weak -/

/-- The constant map `[q] → [n]` at the last vertex. -/
abbrev cstLast (q n : SimplexCategory) : q ⟶ n := SimplexCategory.const q n (Fin.last n.len)

/-- The contraction of `θ : [q] → [n]` along `r : [q] → [1]` onto the last vertex. -/
def contr {q n : SimplexCategory} (θ : q ⟶ n) (r : q ⟶ SimplexCategory.mk 1) : q ⟶ n :=
  SimplexCategory.Hom.mk (RelativeCategoryHammocks.DeltaComma.stdContractionFun n.len θ.toOrderHom r.toOrderHom)

lemma contr_comp {q q' n : SimplexCategory} (θ' : q' ⟶ q) (θ : q ⟶ n)
    (r : q ⟶ SimplexCategory.mk 1) : contr (θ' ≫ θ) (θ' ≫ r) = θ' ≫ contr θ r := by
  ext j : 3; rfl

/-- The contracted chain. -/
def h₁fun {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p)
    (r : q ⟶ SimplexCategory.mk 1) : ComposableArrows (Pres L q) p :=
  liftChain (under c) (y0 c) (contr (θl c) r)

lemma contr_of_zero {q n : SimplexCategory} (θ : q ⟶ n) (r : q ⟶ SimplexCategory.mk 1)
    (hr : ∀ j, r.toOrderHom j = 0) : contr θ r = θ := by
  ext j : 3
  change (if r.toOrderHom j = 0 then θ.toOrderHom j else Fin.last n.len) = θ.toOrderHom j
  rw [ite_eq_left (hr j)]

lemma contr_of_one {q n : SimplexCategory} (θ : q ⟶ n) (r : q ⟶ SimplexCategory.mk 1)
    (hr : ∀ j, r.toOrderHom j = 1) : contr θ r = cstLast q n := by
  ext j : 3
  change (if r.toOrderHom j = 0 then θ.toOrderHom j else Fin.last n.len) = Fin.last n.len
  rw [ite_eq_right (by rw [hr j]; decide)]

variable (L)

/-! ### The second augmentation is levelwise weak -/

variable {L}

/-- The terminal presentation `([q], x, 𝟙)`. -/
def T {q : SimplexCategory} (x : L.obj (op q)) : Pres L q := ⟨op q, x, 𝟙 q⟩

/-- The presented simplex `θ^* y`. -/
def π {q : SimplexCategory} (a : Pres L q) : L.obj (op q) := L.map a.θ.op a.y

lemma π_hom {q : SimplexCategory} {a b : Pres L q} (f : a ⟶ b) : π a = π b := by
  unfold π
  rw [← f.hy, ← Functor.map_comp_apply, ← Quiver.Hom.op_unop f.f, ← op_comp, f.hθ]

lemma π_T {q : SimplexCategory} (x : L.obj (op q)) : π (T x) = x := by
  unfold π T
  change L.map (𝟙 (op q)) x = x
  exact Functor.map_id_apply L _ x

/-- The retraction onto the terminal presentations. -/
def Φ (q : SimplexCategory) : Pres L q ⥤ Pres L q where
  obj a := T (π a)
  map f := ⟨𝟙 _, by
      change L.map (𝟙 _) (π _) = π _
      rw [Functor.map_id_apply, π_hom f], by
      change 𝟙 q ≫ 𝟙 q = 𝟙 q
      exact Category.id_comp _⟩

lemma const_eq_comp_Φ {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p) :
    (Functor.const _).obj (T (π (c.obj (Fin.last p)))) = c ⋙ Φ q := by
  rw [← lift_eta ((Functor.const (Fin (p + 1))).obj (T (π (c.obj (Fin.last p))))),
    ← lift_eta (c ⋙ Φ q)]
  change liftChain (under ((Functor.const (Fin (p + 1))).obj (T (π (c.obj (Fin.last p))))))
      (π (c.obj (Fin.last p))) (𝟙 q) =
    liftChain (under ((Functor.const (Fin (p + 1))).obj (T (π (c.obj (Fin.last p))))))
      (π (c.obj 0)) (𝟙 q)
  rw [π_hom (c.map (homOfLE (Fin.zero_le (Fin.last p))))]

variable (L)

/-- The section of the second augmentation at level `q`: constant chains at `([q], x, 𝟙)`. -/
def s₂ (q : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).obj (cL L)).obj q ⟶ ((flipFunctor _ _ _).obj (E L)).obj q where
  app p := TypeCat.ofHom fun x => (Functor.const _).obj (T (q := q.unop) x)
  naturality _ _ _ := rfl

lemma s₂_a₂ (q : SimplexCategoryᵒᵖ) :
    s₂ L q ≫ ((flipFunctor _ _ _).map (a₂ L)).app q = 𝟙 _ := by
  ext p x
  exact π_T (q := q.unop) x

lemma a₂_s₂_eq (q : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).map (a₂ L)).app q ≫ s₂ L q = nerveMap (Φ (L := L) q.unop) := by
  ext p c
  exact const_eq_comp_Φ (q := q.unop) c

/-! ### The flag-cut homotopy -/

variable {L}

/-- The vertex map `a(i) = α_{0i}(0)`. -/
abbrev va {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p) (i : Fin (p + 1)) :
    Fin (((under c).obj 0).unop.len + 1) :=
  (α (under c) 0 i (Fin.zero_le i)).toOrderHom 0

/-- The vertex map `b(i) = α_{0p} θ(i)` (for `q = [p]`). -/
abbrev vb {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p) (i : Fin (p + 1)) :
    Fin (((under c).obj 0).unop.len + 1) :=
  (α (under c) 0 (Fin.last p) (Fin.zero_le _)).toOrderHom ((θl c).toOrderHom i)

lemma va_mono {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p) :
    Monotone (va c) := (β (under c)).toOrderHom.monotone

lemma vb_mono {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p) :
    Monotone (vb c) := fun _ _ h =>
  (α (under c) 0 (Fin.last p) _).toOrderHom.monotone ((θl c).toOrderHom.monotone h)

lemma va_le_vb {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (i : Fin (p + 1)) : va c i ≤ vb c i := by
  unfold va vb
  rw [α_apply_comp (under c) (Fin.zero_le i) (Fin.le_last i)]
  exact (α (under c) 0 i _).toOrderHom.monotone (Fin.zero_le _)

/-- The cut vertex map `γ(i) = a(i)` before the cut, `b(i)` after it. -/
def γ {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) :
    SimplexCategory.mk p ⟶ ((under c).obj 0).unop :=
  SimplexCategory.Hom.mk
    { toFun := fun i => if r.toOrderHom i = 0 then va c i else vb c i
      monotone' := fun i j h => by
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact va_mono c h
        · exact (va_mono c h).trans (va_le_vb c j)
        · exfalso
          have := r.toOrderHom.monotone h
          rw [h₂] at this
          exact h₁ (Fin.le_zero_iff.1 this)
        · exact vb_mono c h }

/-- The pointwise value of the homotopy. -/
def hval {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) : L.obj (op (SimplexCategory.mk p)) :=
  L.map (γ c r).op (y0 c)

/-- The diagonal operator of `E`. -/
abbrev dres {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p) :
    ComposableArrows (Pres L (SimplexCategory.mk p')) p' :=
  ((SimplexCategory.toCat.map θ).toFunctor ⋙ c) ⋙ resP θ

lemma γ_zero {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) (hr : ∀ j, r.toOrderHom j = 0) :
    γ c r = β (under c) := by
  ext i : 3
  change (if r.toOrderHom i = 0 then va c i else vb c i) = va c i
  rw [ite_eq_left (hr i)]

lemma γ_one {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) (hr : ∀ j, r.toOrderHom j = 1) :
    γ c r = θl c ≫ α (under c) 0 (Fin.last p) (Fin.zero_le _) := by
  ext i : 3
  change (if r.toOrderHom i = 0 then va c i else vb c i) = vb c i
  rw [ite_eq_right (by rw [hr i]; decide)]

variable (L)

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar
