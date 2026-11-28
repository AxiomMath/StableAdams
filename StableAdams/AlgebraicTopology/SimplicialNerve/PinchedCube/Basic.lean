module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Pinched cubes and prism resolutions: conventions

`I = Δ[1]`, `Qⁿ = Iⁿ` (the pointwise product, a product in `SSet`). `Sⁿ₊` is the degreewise
quotient of `Qⁿ` (coordinates `1, …, n`) identifying, on a face `t_j = 1`, simplices that agree in
the coordinates `t_i`, `i ≥ j` (forgetting those with `i < j`); `Sⁿ₋` uses coordinates
`0, …, n - 1` and forgets the coordinates `t_i`, `i > j`. The relations are imposed on whole
simplices and are stable under the simplicial operators.

The proposed presentation: positive normal flags `B₀ ⊆ ⋯ ⊆ B_q ⊆ [n]`, `B₀ = {r}`, all elements
`≥ r`, restricted along `v : [p] → [q]` by renormalizing at `r' = max B_{v(0)}`; negative normal
flags are the same objects for the reversed order of `[n]` (`T₀ = {s}`, elements `≤ s`,
`s' = min T_{v(0)}`). Ordinal maps act by direct image. `Wⁿ` consists of pairs with
`max B_q ≤ min T_q`; `ρ : W → S₊` forgets `T`, `ψ : S₊ → Δ[•]` sends `B` to `(max B_t)_t`.
-/

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace Pinched

universe u

open SSet

/-! ### Normal flags over a finite linear order -/

/-- **A normal flag**: `B₀ ⊆ ⋯ ⊆ B_q ⊆ α` with `B₀ = {r}` and all elements `≥ r`. -/
@[ext]
structure Flag (α : Type*) [LinearOrder α] (q : ℕ) where
  B : Fin (q + 1) → Finset α
  mono : Monotone B
  r : α
  B0 : B 0 = {r}
  ge : ∀ t, ∀ x ∈ B t, r ≤ x

namespace Flag

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] {p q s : ℕ}

lemma r_mem (F : Flag α q) (t : Fin (q + 1)) : F.r ∈ F.B t :=
  F.mono (Fin.zero_le t) (F.B0 ▸ Finset.mem_singleton_self _)

lemma nonempty (F : Flag α q) (t : Fin (q + 1)) : (F.B t).Nonempty := ⟨_, F.r_mem t⟩

lemma ext' {F G : Flag α q} (h : F.B = G.B) : F = G := by
  have hr : F.r = G.r := by
    have := F.B0; rw [h, G.B0] at this
    exact (Finset.singleton_inj.1 this).symm
  exact Flag.ext h hr

lemma r_eq_max' (F : Flag α q) : F.r = (F.B 0).max' (F.nonempty 0) := by
  simp [F.B0]

/-- **Restriction along `v : [p] → [q]`**: renormalize at `r' = max B_{v(0)}`, keeping the elements
`≥ r'` (that is, `{r'}` and the elements greater than `r'`). -/
def restrict (v : Fin (p + 1) →o Fin (q + 1)) (F : Flag α q) : Flag α p where
  B t := (F.B (v t)).filter fun x => (F.B (v 0)).max' (F.nonempty _) ≤ x
  mono t t' h := Finset.filter_subset_filter _ (F.mono (v.monotone h))
  r := (F.B (v 0)).max' (F.nonempty _)
  B0 := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hle⟩
      exact le_antisymm (Finset.le_max' _ _ hx) hle
    · rintro rfl
      exact ⟨Finset.max'_mem _ _, le_rfl⟩
  ge t x hx := (Finset.mem_filter.1 hx).2

lemma restrict_B (v : Fin (p + 1) →o Fin (q + 1)) (F : Flag α q) (t : Fin (p + 1)) :
    (F.restrict v).B t = (F.B (v t)).filter fun x => (F.B (v 0)).max' (F.nonempty _) ≤ x := rfl

lemma mem_restrict {v : Fin (p + 1) →o Fin (q + 1)} {F : Flag α q} {t : Fin (p + 1)} {x : α} :
    x ∈ (F.restrict v).B t ↔ x ∈ F.B (v t) ∧ (F.B (v 0)).max' (F.nonempty _) ≤ x := Finset.mem_filter

lemma restrict_r (v : Fin (p + 1) →o Fin (q + 1)) (F : Flag α q) :
    (F.restrict v).r = (F.B (v 0)).max' (F.nonempty _) := rfl

lemma max'_le_max' (F : Flag α q) {t t' : Fin (q + 1)} (h : t ≤ t') :
    (F.B t).max' (F.nonempty t) ≤ (F.B t').max' (F.nonempty t') :=
  Finset.max'_subset _ (F.mono h)

/-- **Renormalization keeps maxima**: `max B'_t = max B_{v(t)}`. -/
lemma max'_restrict (v : Fin (p + 1) →o Fin (q + 1)) (F : Flag α q) (t : Fin (p + 1)) :
    ((F.restrict v).B t).max' ((F.restrict v).nonempty t) = (F.B (v t)).max' (F.nonempty _) := by
  have hle := F.max'_le_max' (v.monotone (Fin.zero_le t))
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun x hx => Finset.le_max' _ _ (mem_restrict.1 hx).1
  · exact Finset.le_max' _ _ (mem_restrict.2 ⟨Finset.max'_mem _ _, hle⟩)

lemma restrict_subset (v : Fin (p + 1) →o Fin (q + 1)) (F : Flag α q) (t : Fin (p + 1)) :
    (F.restrict v).B t ⊆ F.B (v t) := fun _ hx => (mem_restrict.1 hx).1

lemma restrict_id (F : Flag α q) : F.restrict OrderHom.id = F := by
  apply ext'
  funext t
  have hr : (F.B ((OrderHom.id : Fin (q + 1) →o Fin (q + 1)) 0)).max' (F.nonempty _) = F.r := by
    simp [F.B0]
  ext x
  rw [mem_restrict]
  constructor
  · exact fun h => h.1
  · intro hx
    exact ⟨hx, hr.le.trans (F.ge t x hx)⟩

lemma restrict_comp (v : Fin (s + 1) →o Fin (p + 1)) (w : Fin (p + 1) →o Fin (q + 1)) (F : Flag α q) :
    (F.restrict w).restrict v = F.restrict (w.comp v) := by
  apply ext'
  funext t
  have h1 : ((F.restrict w).B (v 0)).max' ((F.restrict w).nonempty _) = (F.B (w (v 0))).max' (F.nonempty _) :=
    max'_restrict w F (v 0)
  have hle : (F.B (w 0)).max' (F.nonempty _) ≤ (F.B (w (v 0))).max' (F.nonempty _) :=
    F.max'_le_max' (w.monotone (Fin.zero_le _))
  ext x
  rw [mem_restrict, mem_restrict, mem_restrict]
  constructor
  · rintro ⟨⟨hx, -⟩, h2⟩
    exact ⟨hx, (le_of_eq h1.symm).trans h2⟩
  · rintro ⟨hx, h2⟩
    exact ⟨⟨hx, hle.trans h2⟩, (le_of_eq h1).trans h2⟩

/-- **Direct image** along a monotone map. -/
def image (f : α →o β) (F : Flag α q) : Flag β q where
  B t := (F.B t).image f
  mono t t' h := Finset.image_subset_image (F.mono h)
  r := f F.r
  B0 := by rw [F.B0, Finset.image_singleton]
  ge t x hx := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact f.monotone (F.ge t y hy)

lemma image_B (f : α →o β) (F : Flag α q) (t : Fin (q + 1)) : (F.image f).B t = (F.B t).image f := rfl

lemma image_id (F : Flag α q) : F.image OrderHom.id = F := ext' (funext fun t => Finset.image_id)

lemma image_comp (f : α →o β) (g : β →o γ) (F : Flag α q) : (F.image f).image g = F.image (g.comp f) :=
  ext' (funext fun t => Finset.image_image)

/-- **Direct images commute with renormalization.** -/
lemma image_restrict (f : α →o β) (v : Fin (p + 1) →o Fin (q + 1)) (F : Flag α q) :
    (F.restrict v).image f = (F.image f).restrict v := by
  apply ext'
  funext t
  have hm : ((F.image f).B (v 0)).max' ((F.image f).nonempty _) = f ((F.B (v 0)).max' (F.nonempty _)) :=
    Finset.max'_image f.monotone _ _
  ext y
  rw [image_B, mem_restrict, image_B, hm]
  simp only [Finset.mem_image, mem_restrict]
  constructor
  · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, f.monotone hle⟩
  · rintro ⟨⟨x, hx, rfl⟩, hle⟩
    rcases le_or_gt ((F.B (v 0)).max' (F.nonempty _)) x with h | h
    · exact ⟨x, ⟨hx, h⟩, rfl⟩
    · refine ⟨(F.B (v 0)).max' (F.nonempty _), ⟨F.mono (v.monotone (Fin.zero_le t)) (Finset.max'_mem _ _), le_rfl⟩,
        le_antisymm hle (f.monotone h.le)⟩

end Flag

/-! ### The simplicial sets of normal flags -/

/-- The simplicial set of normal flags in `α`. -/
def flagSSet (α : Type u) [LinearOrder α] : SSet.{u} where
  obj U := Flag α U.unop.len
  map θ := ↾fun F => F.restrict θ.unop.toOrderHom
  map_id U := ConcreteCategory.hom_ext _ _ fun F => Flag.restrict_id F
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun F => (Flag.restrict_comp _ _ F).symm

lemma flagSSet_map (α : Type u) [LinearOrder α] {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (F : (flagSSet α).obj U) :
    (flagSSet α).map θ F = F.restrict θ.unop.toOrderHom := rfl

/-- Direct image along a monotone map is simplicial. -/
def flagMap {α β : Type u} [LinearOrder α] [LinearOrder β] (f : α →o β) : flagSSet α ⟶ flagSSet β where
  app _ := ↾fun F => F.image f
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun F => Flag.image_restrict f _ F

/-- **The positive normal flag model** `n ↦ Sⁿ₊`, cosimplicial by direct images. -/
def SPlus : SimplexCategory ⥤ SSet.{0} where
  obj n := flagSSet (Fin (n.len + 1))
  map α := flagMap α.toOrderHom
  map_id n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun F => Flag.image_id F)
  map_comp α β := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun F =>
    (Flag.image_comp α.toOrderHom β.toOrderHom F).symm)

/-- **The prism resolution** `Wⁿ`: pairs of normal flags with `max B_q ≤ min T_q`. -/
structure WPair (n q : ℕ) where
  P : Flag (Fin (n + 1)) q
  N : Flag (Fin (n + 1))ᵒᵈ q
  le : ∀ x ∈ P.B (Fin.last q), ∀ y ∈ N.B (Fin.last q), x ≤ OrderDual.ofDual y

lemma WPair.ext' {n q : ℕ} {a b : WPair n q} (h1 : a.P = b.P) (h2 : a.N = b.N) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

/-- The simplicial set `Wⁿ`. -/
def W (n : ℕ) : SSet.{0} where
  obj U := WPair n U.unop.len
  map θ := ↾fun w => ⟨w.P.restrict θ.unop.toOrderHom, w.N.restrict θ.unop.toOrderHom, fun x hx y hy =>
    w.le x (w.P.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ hx)) y
      (w.N.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ hy))⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun w => WPair.ext' (Flag.restrict_id _) (Flag.restrict_id _)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun w =>
    WPair.ext' (Flag.restrict_comp _ _ _).symm (Flag.restrict_comp _ _ _).symm

/-- Ordinal maps act on `W` by direct images. -/
def WMap {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : W n ⟶ W m where
  app _ := ↾fun w => ⟨w.P.image α.toOrderHom, w.N.image α.toOrderHom.dual, fun x hx y hy => by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    exact α.toOrderHom.monotone (w.le x' hx' y' hy')⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun w =>
    WPair.ext' (Flag.image_restrict _ _ _) (Flag.image_restrict _ _ _)

/-- **`W` as a cosimplicial simplicial set.** -/
def WF : SimplexCategory ⥤ SSet.{0} where
  obj n := W n.len
  map α := WMap α
  map_id n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun w =>
    WPair.ext' (Flag.image_id _) (Flag.image_id _))
  map_comp α β := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun w =>
    WPair.ext' (Flag.image_comp α.toOrderHom β.toOrderHom _).symm
      (Flag.image_comp α.toOrderHom.dual β.toOrderHom.dual _).symm)

/-- `Sⁿ₊`. -/
abbrev Sp (n : ℕ) : SSet.{0} := flagSSet (Fin (n + 1))

lemma SPlus_obj (n : ℕ) : SPlus.obj ⦋n⦌ = Sp n := rfl

/-- **`ρ : Wⁿ → Sⁿ₊`** forgets the negative flag. -/
def rho (n : ℕ) : W n ⟶ Sp n where
  app _ := ↾fun w => w.P
  naturality _ _ _ := rfl

/-- **`ρ` is cosimplicial.** -/
lemma rho_natural {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : WMap α ≫ rho m = rho n ≫ flagMap α.toOrderHom := rfl

/-- The vertex sequence `(max B_t)_t` of a positive flag. -/
def psiHom {n q : ℕ} (F : Flag (Fin (n + 1)) q) : ⦋q⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => (F.B t).max' (F.nonempty t), fun _ _ h => F.max'_le_max' h⟩

/-! ### The cube and its pinched quotients -/

/-- **The cube `Qⁿ = Δ[1]ⁿ`**, the pointwise product. -/
def cube (n : ℕ) : SSet.{u} where
  obj U := Fin n → (Δ[1] : SSet.{u}).obj U
  map θ := ↾fun x i => (Δ[1] : SSet.{u}).map θ (x i)
  map_id U := ConcreteCategory.hom_ext _ _ fun x => funext fun i => by
    change (Δ[1] : SSet.{u}).map (𝟙 U) (x i) = x i
    rw [Functor.map_id_apply]
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => funext fun i => by
    change (Δ[1] : SSet.{u}).map (θ ≫ θ') (x i) = (Δ[1] : SSet.{u}).map θ' ((Δ[1] : SSet.{u}).map θ (x i))
    rw [Functor.map_comp_apply]

/-- A simplex of `I` is constant at `1`. -/
def IsOne {U : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj U) : Prop :=
  ∀ k, (stdSimplex.objEquiv x).toOrderHom k = 1

lemma IsOne.map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) {x : (Δ[1] : SSet.{u}).obj U} (h : IsOne x) :
    IsOne ((Δ[1] : SSet.{u}).map θ x) := fun k => h _

/-- **The positive relation** on `Qⁿ` (coordinates `1, …, n` ↔ `Fin n`): on the face `t_j = 1`,
simplices agreeing in coordinates `t_i`, `i ≥ j`, are identified. -/
def RelPlus (n : ℕ) {U : SimplexCategoryᵒᵖ} (x y : (cube.{u} n).obj U) : Prop :=
  ∃ j : Fin n, IsOne (x j) ∧ IsOne (y j) ∧ ∀ i, j ≤ i → x i = y i

/-- The degreewise quotient of a simplicial set by a relation stable under the operators. -/
def quot (X : SSet.{u}) (R : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → X.obj U → Prop)
    (hR : ∀ {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) {x y : X.obj U}, R x y → R (X.map θ x) (X.map θ y)) : SSet.{u} where
  obj U := Quot (@R U)
  map θ := ↾Quot.lift (fun x => Quot.mk _ (X.map θ x)) fun _ _ h => Quot.sound (hR θ h)
  map_id U := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Functor.map_id_apply X _ _)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Functor.map_comp_apply X θ θ' _)

/-- The quotient map. -/
def quotπ (X : SSet.{u}) (R : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → X.obj U → Prop) (hR) : X ⟶ quot X R hR where
  app _ := ↾fun x => Quot.mk _ x
  naturality _ _ _ := rfl

/-- **The simplicial quotient's universal property**: maps out of it are maps constant on related
simplices. -/
def quotDesc (X : SSet.{u}) (R : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → X.obj U → Prop) (hR) {Y : SSet.{u}}
    (f : X ⟶ Y) (hf : ∀ {U : SimplexCategoryᵒᵖ} {x y : X.obj U}, R x y → f.app U x = f.app U y) : quot X R hR ⟶ Y where
  app U := ↾Quot.lift (f.app U) fun _ _ h => hf h
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    exact NatTrans.naturality_apply f θ _

lemma quotπ_desc (X : SSet.{u}) (R : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → X.obj U → Prop) (hR) {Y : SSet.{u}}
    (f : X ⟶ Y) (hf) : quotπ X R hR ≫ quotDesc X R hR f hf = f := rfl

lemma quot_hom_ext (X : SSet.{u}) (R : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → X.obj U → Prop) (hR) {Y : SSet.{u}}
    {g g' : quot X R hR ⟶ Y} (h : quotπ X R hR ≫ g = quotπ X R hR ≫ g') : g = g' :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with
    | mk x => exact congrArg (fun F : X ⟶ Y => F.app U x) h)

/-- **The positive pinched cube `Sⁿ₊`** as the actual quotient of `Qⁿ`. -/
def cubePlus (n : ℕ) : SSet.{u} :=
  quot (cube n) (RelPlus n) fun θ _ _ ⟨j, h1, h2, h⟩ => ⟨j, h1.map θ, h2.map θ, fun i hi => by
    change (Δ[1] : SSet.{u}).map θ _ = (Δ[1] : SSet.{u}).map θ _; rw [h i hi]⟩

end Pinched

end StableAdams.SectionedFibrationClassification
