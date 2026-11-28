module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.TruncatedPrecomposition
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Gluing face-compatible families over the boundary of a simplex

Let `Y` be a simplicial object in simplicial sets (bisimplicial set, horizontal index `p`), and
`f_q : Y_q ⊗ (Δ[q] ⊗ L) ⟶ E` a family compatible along injective maps of `SimplexCategory`. For
a subcomplex `K ⊆ L` and a map `a : Y_p ⊗ (Δ[p] ⊗ K) ⟶ E` compatible with the `f_q`, `q < p`,
`glue` is the map on `Y_p ⊗ (∂Δ[p] ∪ Δ[p] ⊗ K)` given by `a` on `Δ[p] ⊗ K` and by
`f_q (θ^* y, e, l)` on a simplex `(y, s, l)` with `s = e ≫ θ` the epi-mono factorization. The
value is independent of the factorization (`fac_indep`), so `glue` is natural.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace Fat

/-- **Epi-mono factorizations in `SimplexCategory` are unique on the nose.** -/
lemma fac_indep {α : Sort*} {Δ : SimplexCategory} {p : ℕ}
    (F : ∀ q : ℕ, (Δ ⟶ ⦋q⦌) → (⦋q⦌ ⟶ ⦋p⦌) → α) {q q' : ℕ}
    (e : Δ ⟶ ⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) (e' : Δ ⟶ ⦋q'⦌) (θ' : ⦋q'⦌ ⟶ ⦋p⦌) [Epi e] [Mono θ]
    [Epi e'] [Mono θ'] (h : e ≫ θ = e' ≫ θ') : F q e θ = F q' e' θ' := by
  have hs : ∀ {r : ℕ} (e₁ : Δ ⟶ ⦋r⦌) (θ₁ : ⦋r⦌ ⟶ ⦋p⦌) [Epi e₁],
      Set.range (e₁ ≫ θ₁).toOrderHom = Set.range θ₁.toOrderHom := by
    intro r e₁ θ₁ _
    have hsurj : Function.Surjective e₁.toOrderHom :=
      SimplexCategory.epi_iff_surjective.1 inferInstance
    change Set.range (θ₁.toOrderHom ∘ e₁.toOrderHom) = _
    rw [Set.range_comp, hsurj.range_eq, Set.image_univ]
  have hr : Set.range θ.toOrderHom = Set.range θ'.toOrderHom := by
    rw [← hs e θ, ← hs e' θ', h]
  have hi : Function.Injective θ.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  have hi' : Function.Injective θ'.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  have hq : q = q' := by
    have c1 := Set.card_range_of_injective hi
    have c2 := Set.card_range_of_injective hi'
    simp only [Fintype.card_fin] at c1 c2
    have : Fintype.card (Set.range θ.toOrderHom) = Fintype.card (Set.range θ'.toOrderHom) := by
      simp only [hr]
    omega
  subst hq
  have hθ : θ = θ' := by
    ext x : 3
    have hmono : StrictMono θ.toOrderHom := θ.toOrderHom.monotone.strictMono_of_injective hi
    have hmono' : StrictMono θ'.toOrderHom := θ'.toOrderHom.monotone.strictMono_of_injective hi'
    have := (OrderEmbedding.range_inj_of_wellFoundedLT (f := OrderEmbedding.ofStrictMono _ hmono)
      (g := OrderEmbedding.ofStrictMono _ hmono')).1 hr
    exact DFunLike.congr_fun this x
  subst hθ
  have he : e = e' := (cancel_mono θ).1 h
  subst he
  rfl

/-- A mono into `[p]` from the factorization of a boundary simplex has smaller length. -/
lemma lt_of_boundary {Δ : SimplexCategory} {p q : ℕ} (e : Δ ⟶ ⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) [Epi e]
    [Mono θ] (hs : ¬ Function.Surjective (e ≫ θ).toOrderHom) : q < p := by
  by_contra hqp
  have hi : Function.Injective θ.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  have hq : p ≤ q := by omega
  have hle : q ≤ p := by simpa using SimplexCategory.len_le_of_mono θ
  have hqe : q = p := le_antisymm hle hq
  subst hqe
  have : Function.Surjective θ.toOrderHom := Finite.injective_iff_surjective.1 hi
  have hsurj : Function.Surjective e.toOrderHom := SimplexCategory.epi_iff_surjective.1 inferInstance
  exact hs (this.comp hsurj)

variable (Y : SimplicialObject SSet.{u}) {E L : SSet.{u}} (K : L.Subcomplex) (p : ℕ)
  (f : ∀ q : ℕ, Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L) ⟶ E)
  (a : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ (K : SSet.{u})) ⟶ E)

/-- The value of the family at a factorization. -/
def fv {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋p⦌)).obj n) (l : L.obj n) (q : ℕ)
    (e : n.unop ⟶ ⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) : E.obj n :=
  (f q).app n ((Y.map θ.op).app n y, (stdSimplex.objEquiv.symm e, l))

/-- The value at the canonical epi-mono factorization. -/
def cv {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋p⦌)).obj n) (s : (Δ[p] : SSet.{u}).obj n)
    (l : L.obj n) : E.obj n :=
  fv Y p f y l (image (stdSimplex.objEquiv s)).len (factorThruImage (stdSimplex.objEquiv s))
    (image.ι (stdSimplex.objEquiv s))

lemma cv_eq {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋p⦌)).obj n) (s : (Δ[p] : SSet.{u}).obj n)
    (l : L.obj n) {q : ℕ} (e : n.unop ⟶ ⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) [Epi e] [Mono θ]
    (h : e ≫ θ = stdSimplex.objEquiv s) : cv Y p f y s l = fv Y p f y l q e θ :=
  fac_indep (fun q e θ => fv Y p f y l q e θ) _ _ e θ (by rw [image.fac, h])

open Classical in
/-- **The glued map** on `Y_p ⊗ (∂Δ[p] ∪ Δ[p] ⊗ K)`. -/
def glueApp (n : SimplexCategoryᵒᵖ)
    (x : (Y.obj (op ⦋p⦌) ⊗ ((∂Δ[p]).unionProd K : SSet.{u})).obj n) : E.obj n :=
  if hl : x.2.1.2 ∈ K.obj n then a.app n (x.1, (x.2.1.1, ⟨x.2.1.2, hl⟩))
  else cv Y p f x.1 x.2.1.1 x.2.1.2

variable {Y p f}

lemma fv_natural {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (y : (Y.obj (op ⦋p⦌)).obj n) (l : L.obj n)
    (q : ℕ) (e : n.unop ⟶ ⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) :
    E.map φ (fv Y p f y l q e θ) =
      fv Y p f ((Y.obj (op ⦋p⦌)).map φ y) (L.map φ l) q (φ.unop ≫ e) θ := by
  let z : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L)).obj n :=
    ((Y.map θ.op).app n y, (stdSimplex.objEquiv.symm e, l))
  have h1 := NatTrans.naturality_apply (f q) φ z
  have h2 := NatTrans.naturality_apply (Y.map θ.op) φ y
  change E.map φ ((f q).app n z) = (f q).app n' _
  rw [← h1]
  change (f q).app n' ((Y.obj (op ⦋q⦌)).map φ ((Y.map θ.op).app n y),
    ((Δ[q] : SSet.{u}).map φ (stdSimplex.objEquiv.symm e), L.map φ l)) = _
  rw [← h2]
  rfl

variable (hf : ∀ {q' q : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) [Mono θ], q < p →
  (Y.map θ.op ▷ (Δ[q'] ⊗ L)) ≫ f q' = (Y.obj (op ⦋q⦌) ◁ (SSet.stdSimplex.map θ ▷ L)) ≫ f q)

include hf in
lemma fv_comp_mono {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋p⦌)).obj n) (l : L.obj n)
    {q q'' : ℕ} (e' : n.unop ⟶ ⦋q''⦌) (θ' : ⦋q''⦌ ⟶ ⦋q⦌) [Mono θ'] (θ : ⦋q⦌ ⟶ ⦋p⦌)
    (hq : q < p) :
    fv Y p f y l q (e' ≫ θ') θ = fv Y p f y l q'' e' (θ' ≫ θ) := by
  let z : (Y.obj (op ⦋q⦌) ⊗ (Δ[q''] ⊗ L)).obj n :=
    ((Y.map θ.op).app n y, (stdSimplex.objEquiv.symm e', l))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hf θ' hq) n) z
  unfold fv
  rw [stdSimplex.objEquiv_symm_comp]
  refine h.symm.trans ?_
  change (f q'').app n ((Y.map θ'.op).app n ((Y.map θ.op).app n y), _) = _
  rw [op_comp, Functor.map_comp]
  rfl

include hf in
lemma cv_natural {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (y : (Y.obj (op ⦋p⦌)).obj n)
    (s : (Δ[p] : SSet.{u}).obj n) (hs : s ∈ (∂Δ[p]).obj n) (l : L.obj n) :
    cv Y p f ((Y.obj (op ⦋p⦌)).map φ y) ((Δ[p] : SSet.{u}).map φ s) (L.map φ l) =
      E.map φ (cv Y p f y s l) := by
  let e := factorThruImage (stdSimplex.objEquiv s)
  let θ := image.ι (stdSimplex.objEquiv s)
  let e'' := factorThruImage (φ.unop ≫ e)
  let θ'' := image.ι (φ.unop ≫ e)
  have hfac : e'' ≫ (θ'' ≫ θ) = stdSimplex.objEquiv ((Δ[p] : SSet.{u}).map φ s) := by
    rw [← Category.assoc, image.fac, Category.assoc, image.fac]
    rfl
  have hq := lt_of_boundary e θ (by rw [image.fac]; exact hs)
  rw [cv_eq Y p f _ _ _ e'' (θ'' ≫ θ) hfac, ← fv_comp_mono hf _ _ _ _ _ hq, image.fac]
  exact (fv_natural φ y l _ e θ).symm

variable (f) in
/-- Compatibility of `a` with the family on proper faces. -/
def FaceCompat : Prop := ∀ {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) [Mono θ], q < p →
  (Y.obj (op ⦋p⦌) ◁ (SSet.stdSimplex.map θ ▷ (K : SSet.{u}))) ≫ a =
    (Y.map θ.op ▷ (Δ[q] ⊗ (K : SSet.{u}))) ≫ (Y.obj (op ⦋q⦌) ◁ (Δ[q] ◁ K.ι)) ≫ f q

variable {K a}

lemma faceCompat_apply (ha : FaceCompat K f a) {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) [Mono θ] (hq : q < p)
    {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋p⦌)).obj n) (e : n.unop ⟶ ⦋q⦌) (k : K.obj n) :
    a.app n (y, (stdSimplex.objEquiv.symm (e ≫ θ), k)) = fv Y p f y k.1 q e θ := by
  let z : (Y.obj (op ⦋p⦌) ⊗ (Δ[q] ⊗ (K : SSet.{u}))).obj n := (y, (stdSimplex.objEquiv.symm e, k))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (ha θ hq) n) z
  refine Eq.trans ?_ h
  change _ = a.app n (y, ((SSet.stdSimplex.map θ).app n (stdSimplex.objEquiv.symm e), k))
  rw [← stdSimplex.objEquiv_symm_comp]

lemma a_eq_cv (ha : FaceCompat K f a) {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋p⦌)).obj n)
    (s : (Δ[p] : SSet.{u}).obj n) (hs : s ∈ (∂Δ[p]).obj n) (k : K.obj n) :
    a.app n (y, (s, k)) = cv Y p f y s k.1 := by
  have hfac := image.fac (stdSimplex.objEquiv s)
  have hq := lt_of_boundary (factorThruImage (stdSimplex.objEquiv s))
    (image.ι (stdSimplex.objEquiv s)) (by rw [hfac]; exact hs)
  have h := faceCompat_apply ha (image.ι (stdSimplex.objEquiv s)) hq y (factorThruImage (stdSimplex.objEquiv s)) k
  rw [hfac, Equiv.symm_apply_apply] at h
  exact h

open Classical in
include hf in
/-- **The glued map** `Y_p ⊗ (∂Δ[p] ∪ Δ[p] ⊗ K) ⟶ E`. -/
def glue (ha : FaceCompat K f a) :
    Y.obj (op ⦋p⦌) ⊗ ((∂Δ[p]).unionProd K : SSet.{u}) ⟶ E where
  app n := TypeCat.ofHom (glueApp Y K p f a n)
  naturality n n' φ := by
    ext x
    obtain ⟨y, ⟨⟨s, l⟩, hx⟩⟩ := x
    change glueApp Y K p f a n' ((Y.obj (op ⦋p⦌)).map φ y,
      ⟨((Δ[p] : SSet.{u}).map φ s, L.map φ l), _⟩) = E.map φ (glueApp Y K p f a n (y, ⟨(s, l), hx⟩))
    unfold glueApp
    dsimp only
    by_cases hl : l ∈ K.obj n
    · have hl' : L.map φ l ∈ K.obj n' := K.map φ hl
      simp only [hl', hl, ↓reduceDIte]
      let z : (Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ (K : SSet.{u}))).obj n := (y, (s, ⟨l, hl⟩))
      exact NatTrans.naturality_apply a φ z
    · simp only [hl, ↓reduceDIte]
      have hs : s ∈ (∂Δ[p]).obj n := by
        rcases (Subcomplex.mem_unionProd_iff _ _ (s, l)).1 hx with h | h
        · exact absurd h hl
        · exact h
      by_cases hl' : L.map φ l ∈ K.obj n'
      · simp only [hl', ↓reduceDIte]
        rw [a_eq_cv ha _ _ ((∂Δ[p]).map φ hs), cv_natural hf φ y s hs]
      · simp only [hl', ↓reduceDIte]
        rw [cv_natural hf φ y s hs]

include hf in
/-- `cv` at any factorization through a mono. -/
lemma cv_comp {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋p⦌)).obj n) (l : L.obj n) {q : ℕ}
    (e : n.unop ⟶ ⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) [Mono θ] (hq : q < p) :
    cv Y p f y (stdSimplex.objEquiv.symm (e ≫ θ)) l = fv Y p f y l q e θ := by
  rw [cv_eq Y p f y _ l (factorThruImage e) (image.ι e ≫ θ)
    (by rw [← Category.assoc, image.fac, Equiv.apply_symm_apply]),
    ← fv_comp_mono hf _ _ _ _ _ hq, image.fac]

/-- The inclusion `Δ[p] ⊗ K ⟶ ∂Δ[p] ∪ Δ[p] ⊗ K`. -/
def incK : Δ[p] ⊗ (K : SSet.{u}) ⟶ ((∂Δ[p]).unionProd K : SSet.{u}) :=
  Subcomplex.lift (Δ[p] ◁ K.ι) (by
    rintro n _ ⟨⟨s, k⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl k.2))

lemma not_surjective_of_lt {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (hq : q < p) {Δ : SimplexCategory}
    (e : Δ ⟶ ⦋q⦌) : ¬ Function.Surjective (e ≫ θ).toOrderHom := by
  intro h
  have h' : Function.Surjective θ.toOrderHom := Function.Surjective.of_comp h
  have := Fintype.card_le_of_surjective _ h'
  simp only [Fintype.card_fin] at this
  change q + 1 ≥ p + 1 at this
  omega

/-- The inclusion of a proper face `Δ[q] ⊗ L ⟶ ∂Δ[p] ∪ Δ[p] ⊗ K`. -/
def incF {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (hq : q < p) : Δ[q] ⊗ L ⟶ ((∂Δ[p]).unionProd K : SSet.{u}) :=
  Subcomplex.lift (SSet.stdSimplex.map θ ▷ L) (by
    rintro n _ ⟨⟨t, l⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
    induction n using Opposite.rec with | op n => ?_
    change ¬ Function.Surjective (stdSimplex.objEquiv ((SSet.stdSimplex.map θ).app _ t)).toOrderHom
    obtain ⟨e, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    rw [← stdSimplex.objEquiv_symm_comp, Equiv.apply_symm_apply]
    exact not_surjective_of_lt θ hq _)

include hf in
/-- **The glued map restricts to `a` on `Δ[p] ⊗ K`.** -/
lemma incK_glue (ha : FaceCompat K f a) :
    (Y.obj (op ⦋p⦌) ◁ incK (K := K) (p := p)) ≫ glue hf ha = a := by
  ext n ⟨y, s, k⟩
  change glueApp Y K p f a n (y, ⟨(s, k.1), _⟩) = _
  unfold glueApp
  simp only [k.2, ↓reduceDIte]
  rfl

include hf in
/-- **The glued map restricts to `f_q` on a proper face.** -/
lemma incF_glue (ha : FaceCompat K f a) {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) [Mono θ] (hq : q < p) :
    (Y.obj (op ⦋p⦌) ◁ incF (K := K) θ hq) ≫ glue hf ha = (Y.map θ.op ▷ (Δ[q] ⊗ L)) ≫ f q := by
  ext n ⟨y, t, l⟩
  change glueApp Y K p f a n (y, ⟨((SSet.stdSimplex.map θ).app n t, l), _⟩) =
    fv Y p f y l q (stdSimplex.objEquiv t) θ
  have ht : (SSet.stdSimplex.map θ).app n t =
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv t ≫ θ) := by
    obtain ⟨e, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    rw [Equiv.apply_symm_apply, stdSimplex.objEquiv_symm_comp]
  unfold glueApp
  by_cases hl : l ∈ K.obj n
  · simp only [hl, ↓reduceDIte]
    rw [← faceCompat_apply ha θ hq y _ ⟨l, hl⟩, ← ht]
  · simp only [hl, ↓reduceDIte]
    rw [← cv_comp hf y l _ θ hq, ← ht]

/-! ### Coskeletal extension -/

section Cosk

variable {N : ℕ}

/-- A map that is bijective in degrees `≤ N` is an isomorphism after `N`-truncation. -/
lemma isIso_tr_of_bijective {B A : SSet.{u}} (i : B ⟶ A)
    (h : ∀ m ≤ N, Function.Bijective (i.app (op ⦋m⦌))) :
    IsIso ((SimplicialObject.truncation N).map i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro c
  induction c using Opposite.rec with | op c => ?_
  obtain ⟨⟨m⟩, hm⟩ := c
  exact (isIso_iff_bijective _).2 (h m hm)

/-- **Coskeletal extension.** If `tr_N i` is an isomorphism, then every map `B ⟶ E` into an
`N`-coskeletal `E` extends uniquely along `i`. -/
lemma bijective_precomp_of_isIso_tr {B A : SSet.{u}} (i : B ⟶ A)
    [IsIso ((SimplicialObject.truncation N).map i)] (E : SSet.{u})
    [SimplicialObject.IsCoskeletal E N] :
    Function.Bijective (fun g : A ⟶ E => i ≫ g) := by
  have e : (fun g : A ⟶ E => i ≫ g) = (MapStar.eE N E B) ∘
      (fun t => (SimplicialObject.truncation N).map i ≫ t) ∘ (MapStar.eE N E A).symm := by
    funext g
    apply (MapStar.eE N E B).symm.injective
    simp only [Function.comp_apply, Equiv.symm_apply_apply, MapStar.eE_symm_apply,
      Functor.map_comp]
  rw [e]
  refine (MapStar.eE N E B).bijective.comp (Function.Bijective.comp ?_
    (MapStar.eE N E A).symm.bijective)
  refine ⟨fun t t' h => (cancel_epi _).1 h, fun t => ⟨inv ((SimplicialObject.truncation N).map i) ≫ t,
    by simp⟩⟩

/-- The inclusion `Y_p ⊗ (∂Δ[p] ∪ Δ[p] ⊗ K) ⟶ Y_p ⊗ (Δ[p] ⊗ L)` is an isomorphism after
`N`-truncation when `N < p`. -/
instance isIso_tr_unionProd (Z : SSet.{u}) {L : SSet.{u}} (K : L.Subcomplex) {p : ℕ}
    [Fact (N < p)] :
    IsIso ((SimplicialObject.truncation N).map (Z ◁ ((∂Δ[p]).unionProd K).ι)) := by
  refine isIso_tr_of_bijective _ fun m hm => ⟨?_, ?_⟩
  · rintro ⟨z, x⟩ ⟨z', x'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (Subtype.ext h2)
  · rintro ⟨z, s, l⟩
    have hp : m < p := lt_of_le_of_lt hm (Fact.out)
    have hs : s ∈ (∂Δ[p]).obj (op ⦋m⦌) := by
      rw [boundary_obj_eq_univ m p hp]; trivial
    exact ⟨(z, ⟨(s, l), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hs)⟩), rfl⟩

end Cosk

end Fat

end StableAdams.EtaleHomotopyType
