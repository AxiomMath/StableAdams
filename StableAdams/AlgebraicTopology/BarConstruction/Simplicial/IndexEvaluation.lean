module

public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.IndexEvaluationUniverseZero
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.UniversePolymorphic
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeRetraction
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.NatTransHomotopy
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Universe-general evaluation of the simplicial-index bar

The one-index evaluation, for a simplicial set `L` in an
arbitrary universe (`SimplicialIndexBarEvaluation.IndexBar` is restricted to `SSet.{0}`). `B L = 𝖻(Δᵒᵖ, L)` is
`BarU.real (BarU.discrete L)`; its `p`-simplices are chains `σ : [n₀] ← ⋯ ← [n_p]` of `Δᵒᵖ`
with `x₀ ∈ L_{n₀}`.

* `ev L : B L ⟶ L`, `(σ, x₀) ↦ β^* x₀`, `β(i) = α_{0i}(0)` (`ev_app`); natural in `L`
  (`ev_naturality`); weak (`ev_weak`). The proof is that of `SimplicialIndexBarEvaluation.IndexBar`: the bisimplicial
  set `E` of chains of presentations, its two levelwise weak augmentations and the flag-cut
  homotopy.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.IndexBarU

open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar (α α_comp α_id α_apply_comp β β_apply res res_α β_res)

variable (L : SSet.{u})

/-- `𝖻(Δᵒᵖ, L)`. -/
abbrev B : SSet.{u} := BarU.real (BarU.discrete L)

/-- **The evaluation** `ev L : 𝖻(Δᵒᵖ, L) ⟶ L`, `(σ, x₀) ↦ β^* x₀`. -/
def ev : B L ⟶ L where
  app p := TypeCat.ofHom fun z => L.map (β z.1).op z.2
  naturality {p p'} θ := by
    ext z
    change L.map (β (res θ.unop z.1)).op (L.map (BarU.head z.1 θ.unop) z.2) =
      L.map θ (L.map (β z.1).op z.2)
    refine (Functor.map_comp_apply L _ _ z.2).symm.trans
      ((congrArg (fun f => L.map f z.2) ?_).trans (Functor.map_comp_apply L _ _ z.2))
    apply Quiver.Hom.unop_inj
    exact β_res θ.unop z.1

lemma ev_app {p : SimplexCategoryᵒᵖ} (z : (B L).obj p) : (ev L).app p z = L.map (β z.1).op z.2 :=
  rfl

/-- `𝖻(Δᵒᵖ, -)` on maps. -/
def Bmap {L L' : SSet.{u}} (φ : L ⟶ L') : B L ⟶ B L' where
  app p := TypeCat.ofHom fun z => ⟨z.1, φ.app _ z.2⟩
  naturality {p p'} θ := by
    ext z
    change (⟨res θ.unop z.1, φ.app _ (L.map (BarU.head z.1 θ.unop) z.2)⟩ : (B L').obj p') =
      ⟨res θ.unop z.1, L'.map (BarU.head z.1 θ.unop) (φ.app _ z.2)⟩
    exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply φ _ z.2))

/-- **Naturality of the evaluation in `L`.** -/
theorem ev_naturality {L L' : SSet.{u}} (φ : L ⟶ L') : Bmap φ ≫ ev L' = ev L ≫ φ := by
  ext p z
  exact (NatTrans.naturality_apply φ _ z.2).symm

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
def E : Bisimplicial.BisSet.{u} where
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

/-- **The first augmentation** `a₁ : E ⟶ 𝖡(Δᵒᵖ, L)`, forgetting the presenting maps. -/
def a₁ : E L ⟶ BarU.bar (BarU.discrete L) where
  app p :=
    { app := fun q => TypeCat.ofHom fun c => ⟨c ⋙ forgetP _, (c.obj 0).y⟩
      naturality := fun _ _ _ => rfl }
  naturality {p p'} θ := by
    ext q c
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (c.map (homOfLE (Fin.zero_le _))).hy.symm

/-- The constant bisimplicial set on `L` (inner direction). -/
abbrev cL : Bisimplicial.BisSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj L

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

lemma liftChain_y0 {q : SimplexCategory} {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p)
    (x : L.obj (σ.obj 0)) (t : q ⟶ (σ.obj (Fin.last p)).unop) :
    ((liftChain σ x t).obj 0).y = x := by
  change L.map (α σ 0 0 le_rfl).op x = x
  rw [α_id]; exact Functor.map_id_apply L _ x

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

lemma h₁fun_resP {q q' : SimplexCategory} (θ' : q' ⟶ q) {p : ℕ}
    (c : ComposableArrows (Pres L q) p) (r : q ⟶ SimplexCategory.mk 1) :
    h₁fun (c ⋙ resP θ') (θ' ≫ r) = h₁fun c r ⋙ resP θ' := by
  change liftChain (under c) (y0 c) (contr (θ' ≫ θl c) (θ' ≫ r)) =
    liftChain (under c) (y0 c) (contr (θl c) r) ⋙ resP θ'
  rw [contr_comp, liftChain_resP]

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

lemma h₁fun_zero {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p)
    (r : q ⟶ SimplexCategory.mk 1) (hr : ∀ j, r.toOrderHom j = 0) : h₁fun c r = c := by
  unfold h₁fun
  rw [contr_of_zero _ r hr]
  exact lift_eta c

lemma h₁fun_one {q : SimplexCategory} {p : ℕ} (c : ComposableArrows (Pres L q) p)
    (r : q ⟶ SimplexCategory.mk 1) (hr : ∀ j, r.toOrderHom j = 1) :
    h₁fun c r = liftChain (under c) (y0 c) (cstLast _ _) := by
  unfold h₁fun
  rw [contr_of_one _ r hr]

variable (L)

/-- The section `(σ, x) ↦ liftChain σ x (const last)`. -/
def s₁ (p : SimplexCategoryᵒᵖ) : (BarU.bar (BarU.discrete L)).obj p ⟶ (E L).obj p where
  app q := TypeCat.ofHom fun z => liftChain z.1 z.2 (cstLast q.unop _)
  naturality q q' θ' := by
    ext z
    exact (liftChain_resP θ'.unop z.1 z.2 (cstLast q.unop _)).symm

lemma s₁_a₁ (p : SimplexCategoryᵒᵖ) : s₁ L p ≫ (a₁ L).app p = 𝟙 _ := by
  ext q z
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact liftChain_y0 (q := q.unop) z.1 z.2 (cstLast _ _)

/-- The contraction homotopy of the presenting maps. -/
def H₁ (p : SimplexCategoryᵒᵖ) : (E L).obj p ⊗ Δ[1] ⟶ (E L).obj p where
  app q := TypeCat.ofHom fun z => h₁fun z.1 (SSet.stdSimplex.objEquiv z.2)
  naturality q q' θ' := by
    ext z
    exact h₁fun_resP θ'.unop z.1 (SSet.stdSimplex.objEquiv z.2)

lemma ι₀_H₁ (p : SimplexCategoryᵒᵖ) : SSet.ι₀ ≫ H₁ L p = 𝟙 _ := by
  ext q c
  exact h₁fun_zero (q := q.unop) c _ (fun _ => rfl)

lemma ι₁_H₁ (p : SimplexCategoryᵒᵖ) : SSet.ι₁ ≫ H₁ L p = (a₁ L).app p ≫ s₁ L p := by
  ext q c
  exact h₁fun_one (q := q.unop) c _ (fun _ => rfl)

theorem a₁_weak (p : SimplexCategoryᵒᵖ) : SSetW.IsWeakEquivalence ((a₁ L).app p) :=
  RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_of_deformation _ (s₁ L p) (s₁_a₁ L p) (H₁ L p)
    (ι₀_H₁ L p) (ι₁_H₁ L p)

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

/-- The comparison `η : 𝟭 ⟶ Φ`, `a ⟶ ([q], θ^* y, 𝟙)` along `θ`. -/
def η (q : SimplexCategory) : 𝟭 (Pres L q) ⟶ Φ q where
  app a := ⟨a.θ.op, rfl, Category.id_comp _⟩
  naturality a b f := by
    apply hom_ext
    apply Quiver.Hom.unop_inj
    change b.θ ≫ (f : PresHom a b).f.unop = 𝟙 q ≫ a.θ
    rw [Category.id_comp, f.hθ]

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

theorem a₂_weak (q : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence (((flipFunctor _ _ _).map (a₂ L)).app q) := by
  refine SimplicialIndexBarEvaluation.LeafCollapse.weak_of_comp_of_comp (g := s₂ L q)
    (h := ((flipFunctor _ _ _).map (a₂ L)).app q) ?_ ?_
  · rw [a₂_s₂_eq]
    exact Generic.nerveMap_weak_of_natTrans (η q.unop) (SSetW.isWeakEquivalence_id _)
  · rw [s₂_a₂]
    exact SSetW.isWeakEquivalence_id _

/-! ### The flag-cut homotopy -/

lemma weak_of_comp_right {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SSetW.IsWeakEquivalence f) (hfg : SSetW.IsWeakEquivalence (f ≫ g)) :
    SSetW.IsWeakEquivalence g := by
  unfold SSetW.IsWeakEquivalence at *
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hfg
  exact (IsWeakHomotopyEquivalence.comp_iff_right hf).1 hfg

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

lemma γ_apply_zero {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) (i : Fin (p + 1))
    (h : r.toOrderHom i = 0) : (γ c r).toOrderHom i = va c i := ite_eq_left h

lemma γ_apply_one {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) (i : Fin (p + 1))
    (h : ¬ r.toOrderHom i = 0) : (γ c r).toOrderHom i = vb c i := ite_eq_right h

lemma γ_dres {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) :
    γ (dres θ c) (θ ≫ r) ≫ α (under c) 0 (θ.toOrderHom 0) (Fin.zero_le _) = θ ≫ γ c r := by
  ext i : 3
  by_cases hc : r.toOrderHom (θ.toOrderHom i) = 0
  · exact (congrArg (fun x => (α (under c) 0 (θ.toOrderHom 0) (Fin.zero_le _)).toOrderHom x)
      (γ_apply_zero (dres θ c) (θ ≫ r) i hc)).trans
      ((α_apply_comp (under c) (Fin.zero_le (θ.toOrderHom 0))
        (θ.toOrderHom.monotone (Fin.zero_le i)) 0).symm.trans
        (γ_apply_zero c r (θ.toOrderHom i) hc).symm)
  · have hθ := (c.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last p'))))).hθ
    have B : (c.obj (θ.toOrderHom (Fin.last p'))).θ.toOrderHom (θ.toOrderHom i) =
        (α (under c) (θ.toOrderHom (Fin.last p')) (Fin.last p) (Fin.le_last _)).toOrderHom
          ((θl c).toOrderHom (θ.toOrderHom i)) :=
      (congrArg (fun f => SimplexCategory.Hom.toOrderHom f (θ.toOrderHom i)) hθ).symm
    exact (congrArg (fun x => (α (under c) 0 (θ.toOrderHom 0) (Fin.zero_le _)).toOrderHom x)
      (γ_apply_one (dres θ c) (θ ≫ r) i hc)).trans
      ((α_apply_comp (under c) (Fin.zero_le (θ.toOrderHom 0))
        (θ.toOrderHom.monotone (Fin.le_last _)) _).symm.trans
        ((congrArg (fun x => (α (under c) 0 (θ.toOrderHom (Fin.last p')) (Fin.zero_le _)).toOrderHom x)
          B).trans
          ((α_apply_comp (under c) (Fin.zero_le (θ.toOrderHom (Fin.last p')))
            (Fin.le_last _) _).symm.trans
            (γ_apply_one c r (θ.toOrderHom i) hc).symm)))

lemma hval_dres {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) :
    hval (dres θ c) (θ ≫ r) = L.map θ.op (hval c r) := by
  unfold hval
  have hy := (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).hy
  have e : (α (under c) 0 (θ.toOrderHom 0) (Fin.zero_le _)).op ≫ (γ (dres θ c) (θ ≫ r)).op =
      (γ c r).op ≫ θ.op := by
    apply Quiver.Hom.unop_inj
    exact γ_dres θ c r
  refine (congrArg (fun z => L.map (γ (dres θ c) (θ ≫ r)).op z) hy.symm).trans ?_
  refine (Functor.map_comp_apply L _ _ _).symm.trans ?_
  refine (congrArg (fun f => L.map f (y0 c)) e).trans ?_
  exact Functor.map_comp_apply L _ _ _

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

lemma hval_one {p : ℕ} (c : ComposableArrows (Pres L (SimplexCategory.mk p)) p)
    (r : SimplexCategory.mk p ⟶ SimplexCategory.mk 1) (hr : ∀ j, r.toOrderHom j = 1) :
    hval c r = L.map (c.obj (Fin.last p)).θ.op (c.obj (Fin.last p)).y := by
  unfold hval
  rw [γ_one c r hr, op_comp]
  refine (Functor.map_comp_apply L _ _ _).trans ?_
  exact congrArg (fun z => L.map (c.obj (Fin.last p)).θ.op z)
    (c.map (homOfLE (Fin.zero_le (Fin.last p)))).hy

variable (L)

/-- The diagonal of the constant bisimplicial set on `L` is `L`. -/
def dcL : Bisimplicial.diag.obj (cL L) ≅ L :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- **The flag-cut homotopy** from `ev ∘ a₁` to `a₂`. -/
def Hc : Bisimplicial.diag.obj (E L) ⊗ Δ[1] ⟶ L where
  app p := TypeCat.ofHom fun z => hval (p := p.unop.len) z.1 (SSet.stdSimplex.objEquiv z.2)
  naturality p p' θ := by
    ext z
    exact hval_dres θ.unop z.1 (SSet.stdSimplex.objEquiv z.2)

lemma ι₀_Hc : SSet.ι₀ ≫ Hc L = Bisimplicial.diag.map (a₁ L) ≫ ev L := by
  ext p c
  change L.map (γ c _).op (y0 c) = L.map (β (under c)).op (y0 c)
  rw [γ_zero c _ (fun _ => rfl)]

lemma ι₁_Hc : SSet.ι₁ ≫ Hc L = Bisimplicial.diag.map (a₂ L) ≫ (dcL L).hom := by
  ext p c
  exact hval_one c _ (fun _ => rfl)

/-- The evaluation
`ev L : 𝖻(Δᵒᵖ, L) ⟶ L` is a weak equivalence. -/
theorem ev_weak : SSetW.IsWeakEquivalence (ev L) := by
  have h₁ : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (a₁ L)) :=
    Diagonal.diag_weakEquivalence_of_levelwise _ (a₁_weak L)
  have h₂ : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (a₂ L)) :=
    Diagonal.diag_weakEquivalence_of_levelwise_inner _ (a₂_weak L)
  have h₂' : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (a₂ L) ≫ (dcL L).hom) :=
    h₂.comp (SSetW.isWeakEquivalence_of_isIso _)
  have hom := KanQuillen.homotopic_of_homotopy (Hc L) (ι₀_Hc L) (ι₁_Hc L)
  have h₃ : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (a₁ L) ≫ ev L) :=
    IsWeakHomotopyEquivalence.of_homotopic hom.symm h₂'
  exact weak_of_comp_right h₁ h₃

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.IndexBarU
