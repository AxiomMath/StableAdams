module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section

/-!
# The explicit point-space model of the simplicial sphere `𝒮^i`

For a label space `G` (in the paper: `G = F^×`, the points of `U_1 = 𝔾_m`), the degree-`s` term of
the one-factor sphere `𝒮 = C(U_1 → B)` is the interval cone
`𝒮_s = pt ⨿ S'_s`, `S'_s = pt ⨿ ∐_{a : [s] ↠ [1]} G`
(basepoint = the `a = 0` summand; the second `pt` is the `a = 1` summand), and for `n > 0` the
represented smash power is `𝒮^n_s = pt ⨿ (S'_s)^n`. A simplicial operator `α : [r] → [s]` sends the
summand of `a` to the summand of `a ∘ α`: identity on the label when `a ∘ α` is still mixed, the
basepoint when `a ∘ α = 0`, the `a = 1` point when `a ∘ α = 1`; in the smash power a tuple goes to
the basepoint as soon as one coordinate does. `𝒮^0` is a point by the separate convention.

This is the shape of `sphere-scheme-explicit-models` (`S^n_s = B ⨿ (S'_s)^{×_B n}`,
`S'_s = B ⨿ ∐_{mixed a} U_1`) on points over a field, with the label space carrying any topology
(discrete or analytic). Everything is functorial in arbitrary continuous maps of label spaces.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichFrob

open CategoryTheory Simplicial Topology

universe u v w

/-! ### Interval labels `a : [s] → [1]` -/

section Labels

variable {x y z : SimplexCategory}

/-- The constant label `a = 0`. -/
def IsZeroLabel (a : x ⟶ ⦋1⦌) : Prop := ∀ i, a.toOrderHom i = 0

/-- The constant label `a = 1`. -/
def IsOneLabel (a : x ⟶ ⦋1⦌) : Prop := ∀ i, a.toOrderHom i = 1

/-- A mixed (i.e. surjective) label. -/
def IsMixed (a : x ⟶ ⦋1⦌) : Prop := ¬ IsZeroLabel a ∧ ¬ IsOneLabel a

instance (a : x ⟶ ⦋1⦌) : Decidable (IsZeroLabel a) := by unfold IsZeroLabel; infer_instance
instance (a : x ⟶ ⦋1⦌) : Decidable (IsOneLabel a) := by unfold IsOneLabel; infer_instance
instance (a : x ⟶ ⦋1⦌) : Decidable (IsMixed a) := by unfold IsMixed; infer_instance

theorem IsZeroLabel.comp (α : y ⟶ x) {a : x ⟶ ⦋1⦌} (h : IsZeroLabel a) : IsZeroLabel (α ≫ a) :=
  fun _ => h _

theorem IsOneLabel.comp (α : y ⟶ x) {a : x ⟶ ⦋1⦌} (h : IsOneLabel a) : IsOneLabel (α ≫ a) :=
  fun _ => h _

theorem IsOneLabel.not_isZeroLabel {a : x ⟶ ⦋1⦌} (h : IsOneLabel a) : ¬ IsZeroLabel a :=
  fun h0 => absurd ((h0 0).symm.trans (h 0)) (by decide)

theorem IsZeroLabel.not_isMixed {a : x ⟶ ⦋1⦌} (h : IsZeroLabel a) : ¬ IsMixed a :=
  fun hm => hm.1 h

theorem IsOneLabel.not_isMixed {a : x ⟶ ⦋1⦌} (h : IsOneLabel a) : ¬ IsMixed a :=
  fun hm => hm.2 h

theorem isOneLabel_of_not {a : x ⟶ ⦋1⦌} (h : ¬ IsMixed a) (h0 : ¬ IsZeroLabel a) :
    IsOneLabel a := by
  by_contra h1
  exact h ⟨h0, h1⟩

/-- The mixed labels `a : [s] ↠ [1]`, indexing the copies of `U_1` in `S'_s`; discrete. -/
structure Mixed (x : SimplexCategory) where
  /-- The label. -/
  a : x ⟶ ⦋1⦌
  /-- It is neither constant. -/
  mixed : IsMixed a

instance : TopologicalSpace (Mixed x) := ⊥
instance : DiscreteTopology (Mixed x) := ⟨rfl⟩

end Labels

/-! ### Basepoint collapse -/

section Collapse

variable {ι : Type v} {C : Type w} {D : Type w}

/-- Partial bind: the basepoint `inl` goes to the basepoint. -/
def bindB (h : C → PUnit.{u+1} ⊕ D) : PUnit.{u+1} ⊕ C → PUnit.{u+1} ⊕ D :=
  Sum.elim (fun _ => .inl ⟨⟩) h

@[simp] theorem bindB_inl (h : C → PUnit.{u+1} ⊕ D) (p : PUnit.{u+1}) :
    bindB h (.inl p) = .inl ⟨⟩ := rfl

@[simp] theorem bindB_inr (h : C → PUnit.{u+1} ⊕ D) (c : C) : bindB h (.inr c) = h c := rfl

open Classical in
/-- A tuple goes to the smash basepoint as soon as one coordinate is the basepoint. -/
def collapse (f : ι → PUnit.{u+1} ⊕ C) : PUnit.{u+1} ⊕ (ι → C) :=
  if h : ∀ k, (f k).isRight then .inr fun k => (f k).getRight (h k) else .inl ⟨⟩

@[simp] theorem collapse_inr (c : ι → C) :
    collapse (fun k => (Sum.inr (c k) : PUnit.{u+1} ⊕ C)) = .inr c := by
  unfold collapse
  split_ifs with h
  · rfl
  · exact absurd (fun k => rfl) h

theorem collapse_of_inl {f : ι → PUnit.{u+1} ⊕ C} (k : ι) (p : PUnit.{u+1}) (hk : f k = .inl p) :
    collapse f = .inl ⟨⟩ := by
  unfold collapse
  split_ifs with h
  · have := h k
    rw [hk] at this
    simp at this
  · rfl

theorem exists_eq_inr_or {f : ι → PUnit.{u+1} ⊕ C} :
    (∃ c : ι → C, f = fun k => .inr (c k)) ∨ ∃ k, f k = .inl ⟨⟩ := by
  by_cases h : ∀ k, (f k).isRight
  · exact .inl ⟨fun k => (f k).getRight (h k), by funext k; simp⟩
  · push Not at h
    obtain ⟨k, hk⟩ := h
    refine .inr ⟨k, ?_⟩
    cases hfk : f k with
    | inl p => rfl
    | inr c => rw [hfk] at hk; simp at hk

theorem collapse_bind (h : C → PUnit.{u+1} ⊕ D) (f : ι → PUnit.{u+1} ⊕ C) :
    collapse (fun k => bindB h (f k)) = bindB (fun c => collapse fun k => h (c k)) (collapse f) := by
  rcases exists_eq_inr_or (f := f) with ⟨c, rfl⟩ | ⟨k, hk⟩
  · simp
  · rw [collapse_of_inl k ⟨⟩ hk, collapse_of_inl k ⟨⟩ (by rw [hk]; rfl)]
    rfl

theorem collapse_map (ψ : C → D) (f : ι → PUnit.{u+1} ⊕ C) :
    collapse (fun k => Sum.map id ψ (f k)) = Sum.map id (fun c k => ψ (c k)) (collapse f) := by
  rcases exists_eq_inr_or (f := f) with ⟨c, rfl⟩ | ⟨k, hk⟩
  · simp only [Sum.map_inr]
    rw [collapse_inr, collapse_inr]
    rfl
  · rw [collapse_of_inl k ⟨⟩ hk, collapse_of_inl k ⟨⟩ (by rw [hk]; rfl)]
    rfl

variable [TopologicalSpace C] [TopologicalSpace D]

theorem continuous_bindB {h : C → PUnit.{u+1} ⊕ D} (hh : Continuous h) : Continuous (bindB h) :=
  continuous_const.sumElim hh

theorem continuous_collapse [Finite ι] :
    Continuous (collapse : (ι → PUnit.{u+1} ⊕ C) → PUnit.{u+1} ⊕ (ι → C)) := by
  rw [continuous_iff_continuousAt]
  intro f
  rcases exists_eq_inr_or (f := f) with ⟨c, rfl⟩ | ⟨k, hk⟩
  · have he : IsOpenEmbedding (Pi.map fun (_ : ι) => (Sum.inr : C → PUnit.{u+1} ⊕ C)) :=
      IsOpenEmbedding.piMap fun _ => IsOpenEmbedding.inr
    refine he.continuousAt_iff.mp ?_
    have : collapse ∘ (Pi.map fun (_ : ι) => (Sum.inr : C → PUnit.{u+1} ⊕ C)) = Sum.inr := by
      funext c
      exact collapse_inr c
    rw [this]
    exact continuous_inr.continuousAt
  · have hmem : f k ∈ Set.range (Sum.inl : PUnit.{u+1} → PUnit.{u+1} ⊕ C) := ⟨⟨⟩, hk.symm⟩
    refine (continuousAt_const (y := (Sum.inl ⟨⟩ : PUnit.{u+1} ⊕ (ι → C)))).congr ?_
    filter_upwards [(continuous_apply k).continuousAt.preimage_mem_nhds
      (isOpen_range_inl.mem_nhds hmem)] with f' hf'
    obtain ⟨p, hp⟩ := hf'
    exact (collapse_of_inl k p hp.symm).symm

end Collapse

/-! ### The point-space model -/

section Model

variable (G : Type u) {H : Type u} {K : Type u}

/-- `S'_s = pt ⨿ (Mixed s × G)`: the complement of the basepoint in `𝒮_s`. -/
abbrev Comp (x : SimplexCategory) : Type u := PUnit.{u+1} ⊕ (Mixed x × G)

/-- `pt ⨿ (S'_s)^n`: the degree-`s` term of the `n`-fold represented smash power of `𝒮`. -/
abbrev Pow (n : ℕ) (x : SimplexCategory) : Type u := PUnit.{u+1} ⊕ (Fin n → Comp G x)

variable {G} {x y z : SimplexCategory}

/-- The simplicial operator `α^*` on the complement, with value in `pt ⨿ S'_r` (`inl` = basepoint). -/
def compMap (α : y ⟶ x) : Comp G x → PUnit.{u+1} ⊕ Comp G y
  | .inl _ => .inr (.inl ⟨⟩)
  | .inr (m, g) =>
    if h : IsMixed (α ≫ m.a) then .inr (.inr (⟨α ≫ m.a, h⟩, g))
    else if IsZeroLabel (α ≫ m.a) then .inl ⟨⟩ else .inr (.inl ⟨⟩)

theorem compMap_id (c : Comp G x) : compMap (𝟙 x) c = .inr c := by
  rcases c with p | ⟨m, g⟩
  · rfl
  · simp only [compMap, Category.id_comp, m.mixed, ↓reduceDIte]

theorem compMap_comp (α : z ⟶ y) (β : y ⟶ x) (c : Comp G x) :
    compMap (α ≫ β) c = bindB (compMap α) (compMap β c) := by
  rcases c with p | ⟨m, g⟩
  · rfl
  · by_cases hb : IsMixed (β ≫ m.a)
    · simp only [compMap, hb, ↓reduceDIte, bindB_inr, Category.assoc]
    · by_cases h0 : IsZeroLabel (β ≫ m.a)
      · have h0' : IsZeroLabel (α ≫ β ≫ m.a) := h0.comp α
        simp only [compMap, hb, ↓reduceDIte, h0, ↓reduceIte, bindB_inl, Category.assoc,
          h0'.not_isMixed, ↓reduceDIte, h0', ↓reduceIte]
      · have h1 : IsOneLabel (α ≫ β ≫ m.a) := (isOneLabel_of_not hb h0).comp α
        simp only [compMap, hb, ↓reduceDIte, h0, ↓reduceIte, bindB_inr, Category.assoc,
          h1.not_isMixed, ↓reduceDIte, h1.not_isZeroLabel, ↓reduceIte]

variable (n : ℕ)

/-- The simplicial operator `α^* : 𝒮^n_s → 𝒮^n_r` of the `n`-fold smash power. -/
def powMap (α : y ⟶ x) : Pow G n x → Pow G n y :=
  bindB fun f => collapse fun k => compMap α (f k)

theorem powMap_id (v : Pow G n x) : powMap n (𝟙 x) v = v := by
  rcases v with p | f
  · rfl
  · simp only [powMap, bindB_inr, compMap_id, collapse_inr]

theorem powMap_comp (α : z ⟶ y) (β : y ⟶ x) (v : Pow G n x) :
    powMap n (α ≫ β) v = powMap n α (powMap n β v) := by
  rcases v with p | f
  · rfl
  · simp only [powMap, bindB_inr, compMap_comp]
    exact collapse_bind _ _

/-- A map of label spaces acting on `S'_s`. -/
def compLab (φ : G → H) : Comp G x → Comp H x := Sum.map id (Prod.map id φ)

/-- A map of label spaces acting on `𝒮^n_s` coordinatewise. -/
def powLab (φ : G → H) : Pow G n x → Pow H n x := Sum.map id fun f k => compLab φ (f k)

theorem compMap_compLab (φ : G → H) (α : y ⟶ x) (c : Comp G x) :
    compMap α (compLab φ c) = Sum.map id (compLab φ) (compMap α c) := by
  rcases c with p | ⟨m, g⟩
  · rfl
  · simp only [compLab, Sum.map_inr, Prod.map_apply, id_eq, compMap]
    split_ifs <;> rfl

theorem powMap_powLab (φ : G → H) (α : y ⟶ x) (v : Pow G n x) :
    powMap n α (powLab n φ v) = powLab n φ (powMap n α v) := by
  rcases v with p | f
  · rfl
  · simp only [powLab, powMap, Sum.map_inr, bindB_inr, compMap_compLab]
    exact collapse_map _ _

theorem powLab_id (v : Pow G n x) : powLab n (id : G → G) v = v := by
  rcases v with p | f
  · rfl
  · simp only [powLab, Sum.map_inr]
    congr 1
    funext k
    rcases f k with p | ⟨m, g⟩ <;> rfl

theorem powLab_comp (φ : G → H) (χ : H → K) (v : Pow G n x) :
    powLab n (χ ∘ φ) v = powLab n χ (powLab n φ v) := by
  rcases v with p | f
  · rfl
  · simp only [powLab, Sum.map_inr]
    congr 1
    funext k
    rcases f k with p | ⟨m, g⟩ <;> rfl

variable [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]

theorem continuous_compMap (α : y ⟶ x) : Continuous (compMap (G := G) α) := by
  refine continuous_sum_dom.mpr ⟨continuous_const, ?_⟩
  refine continuous_prod_of_discrete_left.mpr fun m => ?_
  by_cases h : IsMixed (α ≫ m.a)
  · simp only [Function.comp_def, compMap, h, ↓reduceDIte]
    exact continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
  · simp only [Function.comp_def, compMap, h, ↓reduceDIte]
    exact continuous_const

theorem continuous_powMap (α : y ⟶ x) : Continuous (powMap (G := G) n α) :=
  continuous_bindB (continuous_collapse.comp
    (continuous_pi fun k => (continuous_compMap α).comp (continuous_apply k)))

theorem continuous_compLab {φ : G → H} (hφ : Continuous φ) :
    Continuous (compLab (x := x) φ) :=
  continuous_id.sumMap (continuous_id.prodMap hφ)

theorem continuous_powLab {φ : G → H} (hφ : Continuous φ) :
    Continuous (powLab (x := x) n φ) :=
  continuous_id.sumMap (continuous_pi fun k => (continuous_compLab hφ).comp (continuous_apply k))

end Model

/-! ### Simplicial topological spaces -/

section Simplicial

open Opposite

variable (n : ℕ)

/-- `𝒮^n(G)` (`n`-fold smash power) as a simplicial topological space. -/
def powObj (G : TopCat.{u}) : SimplicialObject TopCat.{u} where
  obj x := TopCat.of (Pow G n x.unop)
  map α := TopCat.ofHom ⟨powMap n α.unop, continuous_powMap n α.unop⟩
  map_id x := by
    ext v
    exact powMap_id n v
  map_comp α β := by
    ext v
    exact powMap_comp n β.unop α.unop v

/-- The map of simplicial topological spaces induced by a continuous map of label spaces. -/
def powMapLab {G H : TopCat.{u}} (φ : G ⟶ H) : powObj n G ⟶ powObj n H where
  app x := TopCat.ofHom ⟨powLab n φ, continuous_powLab n φ.hom.continuous⟩
  naturality x y α := by
    ext v
    exact (powMap_powLab n φ α.unop v).symm

/-- `G ↦ 𝒮^n(G)`, functorial in continuous maps of label spaces. -/
def powFunctor : TopCat.{u} ⥤ SimplicialObject TopCat.{u} where
  obj G := powObj n G
  map φ := powMapLab n φ
  map_id G := by
    ext x v
    exact powLab_id n v
  map_comp φ χ := by
    ext x v
    exact powLab_comp n φ χ v

/-- The graded point-space model `i ↦ 𝒮^i(G)`: a point in rank `0` (separate convention, not an
empty smash) and the represented smash power of `i` copies of `𝒮` for `i > 0`. -/
def sphereModel : ℕ → TopCat.{u} ⥤ SimplicialObject TopCat.{u}
  | 0 => (Functor.const TopCat.{u}).obj ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit))
  | n + 1 => powFunctor (n + 1)

theorem sphereModel_obj_obj_succ (G : TopCat.{u}) (x : SimplexCategoryᵒᵖ) :
    ((sphereModel (n + 1)).obj G).obj x =
      TopCat.of (PUnit.{u+1} ⊕ (Fin (n + 1) → PUnit.{u+1} ⊕ (Mixed x.unop × G))) := rfl

theorem sphereModel_obj_obj_zero (G : TopCat.{u}) (x : SimplexCategoryᵒᵖ) :
    ((sphereModel 0).obj G).obj x = TopCat.of PUnit.{u+1} := rfl

theorem sphereModel_map_app_succ {G H : TopCat.{u}} (φ : G ⟶ H) (x : SimplexCategoryᵒᵖ)
    (v : ((sphereModel (n + 1)).obj G).obj x) :
    ((sphereModel (n + 1)).map φ).app x v = powLab (x := x.unop) (n + 1) φ v := rfl

theorem sphereModel_obj_map_succ (G : TopCat.{u}) {x y : SimplexCategoryᵒᵖ} (α : x ⟶ y)
    (v : ((sphereModel (n + 1)).obj G).obj x) :
    ((sphereModel (n + 1)).obj G).map α v = powMap (n + 1) α.unop v := rfl

end Simplicial

end StableAdams.ArithmeticFractureSquare.TeichFrob

end
