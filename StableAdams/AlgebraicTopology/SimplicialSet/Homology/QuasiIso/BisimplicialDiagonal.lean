module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Anodyne
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Homology of bisimplicial sets: columnwise quasi-isomorphisms and the diagonal

A bisimplicial set is `X : SimplicialObject SSet`, with `X.obj (op ⦋a⦌)` the inner simplicial
set in outer degree `a`. For a commutative ring `R` we prove:

* `quasiIso_iff_coneAcyclic`: an elementwise (mapping-cone) description of quasi-isomorphisms
  of `ℕ`-graded chain complexes of `R`-modules;
* `quasiIso_totMap` (column lemma): a morphism of first-quadrant bicomplexes of `R`-modules
  which is a quasi-isomorphism on every column induces a quasi-isomorphism on total complexes
  `tot` (total differential `d_h + (-1)^a d_v`); the proof is a finite staircase argument;
* `FreeModels.natTrans`, `FreeModels.homotopy`: the method of acyclic models;
* `eilenbergZilber` (generalized Eilenberg–Zilber theorem, Dold–Puppe): a natural chain homotopy
  equivalence between the total complex of `R[X_{•,•}]` and the unnormalized chains of the
  diagonal `diagFunctor.obj X`, built by acyclic models on the bisimplices `Δ[a] ⊠ Δ[b]`
  (acyclicity from extra degeneracies and the column lemma);
* `quasiIso_diag_of_columnwise`, `isIso_homologyMap_diag_of_columnwise`: if every column map
  `X_{a,•} ⟶ Y_{a,•}` induces isomorphisms on `R`-homology, so does `diag f`.
-/

open CategoryTheory Limits Opposite

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

section ElementwiseQuasiIso

variable {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Elementwise surjectivity on homology in degree `n`. -/
def HomologySurjAt (φ : K ⟶ L) (n : ℕ) : Prop :=
  ∀ y : L.X n, (L.d n (n - 1)).hom y = 0 →
    ∃ x : K.X n, (K.d n (n - 1)).hom x = 0 ∧
      ∃ w : L.X (n + 1), (φ.f n).hom x = y + (L.d (n + 1) n).hom w

/-- Elementwise injectivity on homology in degree `n`. -/
def HomologyInjAt (φ : K ⟶ L) (n : ℕ) : Prop :=
  ∀ x : K.X n, (K.d n (n - 1)).hom x = 0 → ∀ w : L.X (n + 1),
    (φ.f n).hom x = (L.d (n + 1) n).hom w → ∃ v : K.X (n + 1), x = (K.d (n + 1) n).hom v

theorem quasiIsoAt_iff_elementwise (φ : K ⟶ L) (n : ℕ) :
    QuasiIsoAt φ n ↔ HomologySurjAt φ n ∧ HomologyInjAt φ n := by
  rw [quasiIsoAt_iff' φ (n + 1) n (n - 1) (ChainComplex.prev ℕ n) (down_nat_next n)]
  set S₁ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (n + 1) n (n - 1)).obj K
  set S₂ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (n + 1) n (n - 1)).obj L
  set ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) (n + 1) n (n - 1)).map φ
  have hK : ∀ x ∈ LinearMap.ker S₁.g.hom, ψ.τ₂.hom x ∈ LinearMap.ker S₂.g.hom := by
    intro x h1
    simp only [LinearMap.mem_ker] at h1 ⊢
    have := congrArg (fun f => f.hom x) ψ.comm₂₃
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, h1, map_zero]
  let φK : LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
    ψ.τ₂.hom.restrict (p := LinearMap.ker S₁.g.hom) (q := LinearMap.ker S₂.g.hom) hK
  have hfK : ∀ y : S₁.X₁, φK (S₁.moduleCatToCycles y) = S₂.moduleCatToCycles (ψ.τ₁.hom y) := by
    intro y
    apply Subtype.ext
    change ψ.τ₂.hom (S₁.f.hom y) = S₂.f.hom (ψ.τ₁.hom y)
    have := congrArg (fun f => f.hom y) ψ.comm₁₂
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this.symm
  have hle : LinearMap.range S₁.moduleCatToCycles ≤
      (LinearMap.range S₂.moduleCatToCycles).comap φK := by
    rintro _ ⟨y, rfl⟩
    exact ⟨ψ.τ₁.hom y, (hfK y).symm⟩
  let γ : ShortComplex.LeftHomologyMapData ψ S₁.moduleCatLeftHomologyData
      S₂.moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom φK
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ φK hle)
      commi := by ext x; rfl
      commf' := by ext y; exact hfK y
      commπ := by ext x; rfl }
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (Submodule.mapQ _ _ φK hle) ↔ _
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro y hy
      obtain ⟨q, hq⟩ := hsurj (Submodule.Quotient.mk ⟨y, hy⟩)
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hq
      obtain ⟨w, hw⟩ := hq
      refine ⟨x, hx, w, ?_⟩
      have := congrArg Subtype.val hw
      change (L.d (n + 1) n).hom w = (φ.f n).hom x - (show L.X n from y) at this
      rw [this]; abel
    · intro x hx w hw
      have h0 : Submodule.mapQ _ _ φK hle (Submodule.Quotient.mk ⟨x, hx⟩) = 0 := by
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨w, Subtype.ext hw.symm⟩
      rw [← map_zero (Submodule.mapQ _ _ φK hle)] at h0
      have := hinj h0
      rw [Submodule.Quotient.mk_eq_zero] at this
      obtain ⟨v, hv⟩ := this
      exact ⟨v, (congrArg Subtype.val hv).symm⟩
  · rintro ⟨hsurj, hinj⟩
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨w, hw⟩ := hq
      obtain ⟨v, hv⟩ := hinj x hx w (congrArg Subtype.val hw).symm
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨v, Subtype.ext hv.symm⟩
    · intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, hx, w, hw⟩ := hsurj y hy
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      refine ⟨w, Subtype.ext ?_⟩
      change (L.d (n + 1) n).hom w = (φ.f n).hom x - (show L.X n from y)
      rw [hw]; abel

theorem quasiIso_iff_elementwise (φ : K ⟶ L) :
    QuasiIso φ ↔ ∀ n, HomologySurjAt φ n ∧ HomologyInjAt φ n := by
  rw [quasiIso_iff]
  exact forall_congr' fun n => quasiIsoAt_iff_elementwise φ n

end ElementwiseQuasiIso

section ConeAcyclic

variable {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Acyclicity of the mapping cone of `g`, stated elementwise and without forming the cone:
every cone cycle `(u, y)` is a cone boundary. -/
def ConeAcyclic (g : K ⟶ L) : Prop :=
  (∀ y : L.X 0, ∃ u' : K.X 0, ∃ y' : L.X 1, y = (g.f 0).hom u' + (L.d 1 0).hom y') ∧
  ∀ (k : ℕ) (u : K.X k) (y : L.X (k + 1)), (∀ j, (K.d k j).hom u = 0) →
    (g.f k).hom u + (L.d (k + 1) k).hom y = 0 →
    ∃ u' : K.X (k + 1), ∃ y' : L.X (k + 2),
      u = -(K.d (k + 1) k).hom u' ∧ y = (g.f (k + 1)).hom u' + (L.d (k + 2) (k + 1)).hom y'

theorem cycle_iff_forall_d (M : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) (x : M.X k) :
    (M.d k (k - 1)).hom x = 0 ↔ ∀ j, (M.d k j).hom x = 0 := by
  refine ⟨fun h j => ?_, fun h => h _⟩
  by_cases hj : j + 1 = k
  · cases k with
    | zero => omega
    | succ k =>
      obtain rfl : j = k := by omega
      exact h
  · rw [M.shape k j (by simpa using hj)]; rfl

theorem quasiIso_iff_coneAcyclic (g : K ⟶ L) : QuasiIso g ↔ ConeAcyclic g := by
  rw [quasiIso_iff_elementwise]
  constructor
  · intro h
    refine ⟨fun y => ?_, fun k u y hu huy => ?_⟩
    · obtain ⟨x, -, w, hw⟩ := (h 0).1 y (by rw [L.shape 0 (0 - 1) (by simp)]; rfl)
      exact ⟨x, -w, by rw [hw, map_neg]; abel⟩
    · have hu' : (K.d k (k - 1)).hom u = 0 := (cycle_iff_forall_d K k u).2 hu
      obtain ⟨v, hv⟩ := (h k).2 u hu' (-y) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left huy)
      have hc : (L.d (k + 1) (k + 1 - 1)).hom ((g.f (k + 1)).hom v + y) = 0 := by
        change (L.d (k + 1) k).hom ((g.f (k + 1)).hom v + y) = 0
        rw [map_add, ← hom_comm_apply, ← hv, huy]
      obtain ⟨x, hx, w, hw⟩ := (h (k + 1)).1 _ hc
      have hx' : (K.d (k + 1) k).hom x = 0 := hx
      refine ⟨x - v, -w, ?_, ?_⟩
      · rw [map_sub, hx', hv]; abel
      · rw [map_sub, hw, map_neg]; abel
  · rintro ⟨h0, h⟩ n
    constructor
    · intro y hy
      cases n with
      | zero =>
        obtain ⟨u', y', hy'⟩ := h0 y
        refine ⟨u', by rw [K.shape 0 (0 - 1) (by simp)]; rfl, -y', ?_⟩
        rw [hy', map_neg]; abel
      | succ k =>
        obtain ⟨u', y', hu', hy'⟩ := h k 0 y (fun j => by simp) (by
          rw [map_zero, zero_add]; exact hy)
        refine ⟨u', ?_, -y', ?_⟩
        · change (K.d (k + 1) k).hom u' = 0
          rw [← neg_eq_zero, ← hu']
        · rw [hy', map_neg]; abel
    · intro x hx w hw
      obtain ⟨u', y', hu', -⟩ := h n x (-w) ((cycle_iff_forall_d K n x).1 hx)
        (by rw [map_neg, hw]; abel)
      exact ⟨-u', by rw [map_neg]; exact hu'⟩

end ConeAcyclic

section Total

variable {R : Type u} [CommRing R]

/-- Indices of total degree `n` in the first quadrant. -/
abbrev Anti (n : ℕ) : Type := {p : ℕ × ℕ // p.1 + p.2 = n}

variable (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The degree-`n` total module of a first-quadrant bicomplex: the product (equivalently,
finite sum) of the `B_{a,b}` with `a + b = n`. -/
abbrev TotX (n : ℕ) : Type u := ∀ p : Anti n, (B.X p.1.1).X p.1.2

theorem dh_dh_apply (a b : ℕ) (x : (B.X (a + 2)).X b) :
    ((B.d (a + 1) a).f b).hom (((B.d (a + 2) (a + 1)).f b).hom x) = 0 := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, B.d_comp_d]; rfl

theorem dv_dv_apply (a b : ℕ) (x : (B.X a).X (b + 2)) :
    ((B.X a).d (b + 1) b).hom (((B.X a).d (b + 2) (b + 1)).hom x) = 0 := by
  rw [← ModuleCat.comp_apply, (B.X a).d_comp_d]; rfl

theorem dh_dv_apply (a b : ℕ) (x : (B.X (a + 1)).X (b + 1)) :
    ((B.d (a + 1) a).f b).hom (((B.X (a + 1)).d (b + 1) b).hom x) =
      ((B.X a).d (b + 1) b).hom (((B.d (a + 1) a).f (b + 1)).hom x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (B.d (a + 1) a).comm]

/-- The total differential `Tot_i → Tot_j` for `i = j + 1`, with the sign `(-1)^a` on the
vertical (inner) differential. -/
noncomputable def totD (i j : ℕ) (h : i = j + 1) : TotX B i →ₗ[R] TotX B j where
  toFun x p := ((B.d (p.1.1 + 1) p.1.1).f p.1.2).hom (x ⟨(p.1.1 + 1, p.1.2), by
      have := p.2; simp only at this ⊢; omega⟩) +
    ((-1 : R) ^ p.1.1) • ((B.X p.1.1).d (p.1.2 + 1) p.1.2).hom (x ⟨(p.1.1, p.1.2 + 1), by
      have := p.2; simp only at this ⊢; omega⟩)
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]
    rw [smul_comm]

theorem totD_apply (i j : ℕ) (h : i = j + 1) (x : TotX B i) (p : Anti j) :
    totD B i j h x p = ((B.d (p.1.1 + 1) p.1.1).f p.1.2).hom (x ⟨(p.1.1 + 1, p.1.2), by
      have := p.2; simp only at this ⊢; omega⟩) +
    ((-1 : R) ^ p.1.1) • ((B.X p.1.1).d (p.1.2 + 1) p.1.2).hom (x ⟨(p.1.1, p.1.2 + 1), by
      have := p.2; simp only at this ⊢; omega⟩) := rfl

theorem totD_totD (i j k : ℕ) (hij : i = j + 1) (hjk : j = k + 1) (x : TotX B i) :
    totD B j k hjk (totD B i j hij x) = 0 := by
  funext p
  simp only [totD_apply, map_add, map_smul, smul_add, smul_smul, Pi.zero_apply]
  rw [dh_dh_apply, dv_dv_apply, dh_dv_apply, pow_succ]
  simp only [smul_zero, zero_add, add_zero, mul_neg, mul_one, neg_smul]
  abel

/-- The total complex of a first-quadrant bicomplex of modules. -/
noncomputable def tot : ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (TotX B n)
  d i j := if h : i = j + 1 then ModuleCat.ofHom (totD B i j h) else 0
  shape i j hij := by
    have : ¬ i = j + 1 := fun h => hij (by simp [h])
    simp [this]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    simp only [hij.symm, hjk.symm, ↓reduceDIte]
    ext x : 2
    exact totD_totD B i j k hij.symm hjk.symm x

theorem tot_d_apply (i j : ℕ) (h : i = j + 1) (x : TotX B i) :
    ((tot B).d i j).hom x = totD B i j h x := by
  subst h
  simp only [tot, ↓reduceDIte]; rfl

variable {B} {B' B'' : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)}

/-- The induced map on total modules. -/
noncomputable def totMapX (φ : B ⟶ B') (n : ℕ) : TotX B n →ₗ[R] TotX B' n where
  toFun x p := ((φ.f p.1.1).f p.1.2).hom (x p)
  map_add' x y := by funext p; simp
  map_smul' r x := by funext p; simp

theorem totMapX_apply (φ : B ⟶ B') (n : ℕ) (x : TotX B n) (p : Anti n) :
    totMapX φ n x p = ((φ.f p.1.1).f p.1.2).hom (x p) := rfl

theorem φ_dh_apply (φ : B ⟶ B') (a b : ℕ) (x : (B.X (a + 1)).X b) :
    ((φ.f a).f b).hom (((B.d (a + 1) a).f b).hom x) =
      ((B'.d (a + 1) a).f b).hom (((φ.f (a + 1)).f b).hom x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, φ.comm]

theorem φ_dv_apply (φ : B ⟶ B') (a b : ℕ) (x : (B.X a).X (b + 1)) :
    ((φ.f a).f b).hom (((B.X a).d (b + 1) b).hom x) =
      ((B'.X a).d (b + 1) b).hom (((φ.f a).f (b + 1)).hom x) :=
  hom_comm_apply (φ.f a) (b + 1) b x

theorem totMapX_totD (φ : B ⟶ B') (i j : ℕ) (h : i = j + 1) (x : TotX B i) :
    totMapX φ j (totD B i j h x) = totD B' i j h (totMapX φ i x) := by
  funext p
  simp only [totMapX_apply, totD_apply, map_add, map_smul, φ_dh_apply, φ_dv_apply]

/-- The induced chain map on total complexes. -/
noncomputable def totMap (φ : B ⟶ B') : tot B ⟶ tot B' where
  f n := ModuleCat.ofHom (totMapX φ n)
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    ext x : 2
    change ((tot B').d i j).hom (totMapX φ i x) = totMapX φ j (((tot B).d i j).hom x)
    rw [tot_d_apply B' i j hij.symm (totMapX φ i x), tot_d_apply B i j hij.symm x]
    exact (totMapX_totD φ i j hij.symm x).symm

theorem totMap_f_apply (φ : B ⟶ B') (n : ℕ) (x : TotX B n) (p : Anti n) :
    ((totMap φ).f n).hom x p = ((φ.f p.1.1).f p.1.2).hom (x p) := rfl

theorem totMap_id : totMap (𝟙 B) = 𝟙 (tot B) := by
  ext n x
  rfl

theorem totMap_comp (φ : B ⟶ B') (ψ : B' ⟶ B'') :
    totMap (φ ≫ ψ) = totMap φ ≫ totMap ψ := by
  ext n x
  rfl

end Total

section Staircase

variable {R : Type u} [CommRing R]
  {B B' : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

theorem sgn_smul_smul {M : Type*} [AddCommGroup M] [Module R M] (a : ℕ) (x : M) :
    ((-1 : R) ^ a) • ((-1 : R) ^ a) • x = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

variable (B) in
/-- The element of `Tot_n` with a single (possibly) nonzero component `v` at `(a, b)`. -/
noncomputable def totSingle (n a b : ℕ) (v : (B.X a).X b) : TotX B n := fun p =>
  if h : p.1.1 = a ∧ p.1.2 = b then cast (by rw [h.1, h.2]) v else 0

theorem totSingle_self (n a b : ℕ) (v : (B.X a).X b) (h : a + b = n) :
    totSingle B n a b v ⟨(a, b), h⟩ = v := by
  simp [totSingle]

theorem totSingle_ne (n a b : ℕ) (v : (B.X a).X b) (p : Anti n)
    (h : ¬ (p.1.1 = a ∧ p.1.2 = b)) : totSingle B n a b v p = 0 := by
  simp only [totSingle, h, ↓reduceDIte]

theorem totSingle_ne_fst (n a b : ℕ) (v : (B.X a).X b) (p : Anti n)
    (h : p.1.1 ≠ a) : totSingle B n a b v p = 0 :=
  totSingle_ne n a b v p (fun h' => h h'.1)

/-- One step of the staircase: subtracting a cone boundary. -/
theorem cone_shift (φ : B ⟶ B') {n : ℕ} (U : TotX B n) (Y : TotX B' (n + 1))
    (SU : TotX B (n + 1)) (SY : TotX B' (n + 2))
    (hU : ∀ m (h : n = m + 1), totD B n m h U = 0)
    (hUY : totMapX φ n U + totD B' (n + 1) n rfl Y = 0)
    (IH : (∀ m (h : n = m + 1), totD B n m h (U + totD B (n + 1) n rfl SU) = 0) →
      totMapX φ n (U + totD B (n + 1) n rfl SU) +
        totD B' (n + 1) n rfl (Y - totMapX φ (n + 1) SU - totD B' (n + 2) (n + 1) rfl SY) = 0 →
      ∃ U' : TotX B (n + 1), ∃ Y' : TotX B' (n + 2),
        U + totD B (n + 1) n rfl SU = -totD B (n + 1) n rfl U' ∧
        Y - totMapX φ (n + 1) SU - totD B' (n + 2) (n + 1) rfl SY =
          totMapX φ (n + 1) U' + totD B' (n + 2) (n + 1) rfl Y') :
    ∃ U' : TotX B (n + 1), ∃ Y' : TotX B' (n + 2),
      U = -totD B (n + 1) n rfl U' ∧
      Y = totMapX φ (n + 1) U' + totD B' (n + 2) (n + 1) rfl Y' := by
  obtain ⟨U', Y', h1, h2⟩ := IH (fun m h => by rw [map_add, hU m h, totD_totD, add_zero])
    (by
      rw [map_sub, map_sub, map_add, totMapX_totD, totD_totD]
      rw [show ∀ a b c : TotX B' n, a + b + (c - b - 0) = a + c by intros; abel]
      exact hUY)
  refine ⟨U' + SU, Y' + SY, ?_, ?_⟩
  · rw [map_add, neg_add, ← h1]; abel
  · rw [map_add, map_add]
    rw [show Y = (Y - totMapX φ (n + 1) SU - totD B' (n + 2) (n + 1) rfl SY) +
      totMapX φ (n + 1) SU + totD B' (n + 2) (n + 1) rfl SY by abel, h2]
    abel

theorem tot_cone_column (φ : B ⟶ B') (hφ : ∀ a, ConeAcyclic (φ.f a)) (n : ℕ) :
    ∀ (c : ℕ) (U : TotX B n) (Y : TotX B' (n + 1)),
      (∀ m (h : n = m + 1), totD B n m h U = 0) →
      totMapX φ n U + totD B' (n + 1) n rfl Y = 0 →
      (∀ p : Anti n, c ≤ p.1.1 → U p = 0) → (∀ p : Anti (n + 1), c ≤ p.1.1 → Y p = 0) →
      ∃ U' : TotX B (n + 1), ∃ Y' : TotX B' (n + 2),
        U = -totD B (n + 1) n rfl U' ∧
        Y = totMapX φ (n + 1) U' + totD B' (n + 2) (n + 1) rfl Y' := by
  intro c
  induction c with
  | zero =>
    intro U Y _ _ hUs hYs
    refine ⟨0, 0, ?_, ?_⟩
    · funext p; simp [hUs p (Nat.zero_le _)]
    · funext p; simp [hYs p (Nat.zero_le _)]
  | succ c ih =>
    intro U Y hU hUY hUs hYs
    rcases (show c ≤ n ∨ c = n + 1 ∨ n + 1 < c by omega) with hc | rfl | hc
    · obtain ⟨k, hk⟩ : ∃ k, c + k = n := ⟨n - c, by omega⟩
      set u := U ⟨(c, k), hk⟩ with hu_def
      set y := ((-1 : R) ^ c) • Y ⟨(c, k + 1), by simp only; omega⟩ with hy_def
      have hu : ∀ j, ((B.X c).d k j).hom u = 0 := by
        intro j
        by_cases hj : j + 1 = k
        · subst hj
          have h1 := congrFun (hU (c + j) (by omega)) ⟨(c, j), rfl⟩
          rw [totD_apply] at h1
          have h0 : U ⟨(c + 1, j), by simp only; omega⟩ = 0 := hUs _ (by simp)
          simp only [h0, map_zero, zero_add, Pi.zero_apply] at h1
          have h2 := congrArg (fun z => ((-1 : R) ^ c) • z) h1
          simpa only [sgn_smul_smul, smul_zero] using h2
        · rw [(B.X c).shape k j (fun h => hj h)]; rfl
      have huy : ((φ.f c).f k).hom u + ((B'.X c).d (k + 1) k).hom y = 0 := by
        have h1 := congrFun hUY ⟨(c, k), hk⟩
        simp only [Pi.add_apply, totMapX_apply, totD_apply, Pi.zero_apply] at h1
        have h0 : Y ⟨(c + 1, k), by simp only; omega⟩ = 0 := hYs _ (by simp)
        rw [h0, map_zero, zero_add] at h1
        rw [hy_def, map_smul]
        exact h1
      obtain ⟨u', y', hu', hy'⟩ := (hφ c).2 k u y hu huy
      apply cone_shift φ U Y (totSingle B (n + 1) c (k + 1) (((-1 : R) ^ c) • u'))
        (totSingle B' (n + 2) c (k + 2) y') hU hUY
      intro hU' hUY'
      apply ih _ _ hU' hUY'
      · rintro ⟨⟨a', b'⟩, hp'⟩ hp
        simp only at hp hp'
        rcases (show c + 1 ≤ a' ∨ a' = c by omega) with h | rfl
        · simp only [Pi.add_apply, totD_apply]
          rw [hUs _ (by simpa using h), totSingle_ne_fst _ _ _ _ _ (by simp only; omega),
            totSingle_ne_fst _ _ _ _ _ (by simp only; omega)]
          simp
        · obtain rfl : b' = k := by omega
          simp only [Pi.add_apply, totD_apply]
          rw [totSingle_ne_fst _ _ _ _ _ (by simp), totSingle_self, map_zero, zero_add,
            map_smul, sgn_smul_smul]
          change u + _ = 0
          rw [hu']; abel
      · rintro ⟨⟨a', b'⟩, hp'⟩ hp
        simp only at hp hp'
        rcases (show c + 1 ≤ a' ∨ a' = c by omega) with h | rfl
        · simp only [Pi.sub_apply, totMapX_apply, totD_apply]
          rw [hYs _ (by simpa using h), totSingle_ne_fst _ _ _ _ _ (by simp only; omega),
            totSingle_ne_fst _ _ _ _ _ (by simp only; omega),
            totSingle_ne_fst _ _ _ _ _ (by simp only; omega)]
          simp
        · obtain rfl : b' = k + 1 := by omega
          simp only [Pi.sub_apply, totMapX_apply, totD_apply]
          rw [totSingle_ne_fst (B := B') (n + 2) a' (k + 2) y' ⟨(a' + 1, k + 1), _⟩ (by simp),
            totSingle_self, totSingle_self, map_zero, zero_add, map_smul]
          have hY : Y ⟨(a', k + 1), hp'⟩ = ((-1 : R) ^ a') • y := by
            rw [hy_def, sgn_smul_smul]
          rw [hY, hy', smul_add]
          abel
    · obtain ⟨u', y', hy'⟩ := (hφ (n + 1)).1 (Y ⟨(n + 1, 0), rfl⟩)
      apply cone_shift φ U Y (totSingle B (n + 1) (n + 1) 0 u')
        (totSingle B' (n + 2) (n + 1) 1 (((-1 : R) ^ (n + 1)) • y')) hU hUY
      intro hU' hUY'
      apply ih _ _ hU' hUY'
      · rintro ⟨⟨a', b'⟩, hp'⟩ hp
        simp only at hp hp'
        omega
      · rintro ⟨⟨a', b'⟩, hp'⟩ hp
        simp only at hp hp'
        obtain rfl : a' = n + 1 := by omega
        obtain rfl : b' = 0 := by omega
        simp only [Pi.sub_apply, totMapX_apply, totD_apply]
        rw [totSingle_ne_fst (B := B') (n + 2) (n + 1) 1 _ ⟨(n + 1 + 1, 0), _⟩ (by simp),
          totSingle_self, totSingle_self, map_zero, zero_add, map_smul, sgn_smul_smul]
        change Y ⟨(n + 1, 0), rfl⟩ - _ - _ = 0
        rw [hy']; abel
    · apply ih U Y hU hUY
      · intro p hp; have := p.2; omega
      · intro p hp; have := p.2; omega

theorem coneAcyclic_totMap (φ : B ⟶ B') (hφ : ∀ a, ConeAcyclic (φ.f a)) :
    ConeAcyclic (totMap φ) := by
  constructor
  · intro Y
    obtain ⟨u', y', hy'⟩ := (hφ 0).1 (Y ⟨(0, 0), rfl⟩)
    refine ⟨totSingle B 0 0 0 u', totSingle B' 1 0 1 y', ?_⟩
    rw [tot_d_apply B' 1 0 rfl]
    funext p
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain rfl : a = 0 := by simp only at hp; omega
    obtain rfl : b = 0 := by simp only at hp; omega
    change Y ⟨(0, 0), hp⟩ = ((φ.f 0).f 0).hom (totSingle B 0 0 0 u' ⟨(0, 0), hp⟩) +
      totD B' 1 0 rfl (totSingle B' 1 0 1 y') ⟨(0, 0), hp⟩
    rw [totD_apply, totSingle_self, totSingle_ne_fst _ _ _ _ _ (by simp), totSingle_self,
      map_zero, zero_add, pow_zero, one_smul]
    exact hy'
  · intro k U Y hU hUY
    have hU' : ∀ m (h : k = m + 1), totD B k m h U = 0 := by
      intro m h
      have h1 := hU m
      rw [tot_d_apply B k m h U] at h1
      exact h1
    have hUY' : totMapX φ k U + totD B' (k + 1) k rfl Y = 0 := by
      have h1 := hUY
      rw [tot_d_apply B' (k + 1) k rfl Y] at h1
      exact h1
    obtain ⟨U', Y', h1, h2⟩ := tot_cone_column φ hφ k (k + 2) U Y hU' hUY'
      (fun p hp => by have := p.2; omega) (fun p hp => by have := p.2; omega)
    refine ⟨U', Y', ?_, ?_⟩
    · rw [tot_d_apply B (k + 1) k rfl]; exact h1
    · rw [tot_d_apply B' (k + 2) (k + 1) rfl]; exact h2

/-- **Column lemma.** A morphism of first-quadrant bicomplexes of modules which is a
quasi-isomorphism on every column induces a quasi-isomorphism of total complexes. -/
theorem quasiIso_totMap (φ : B ⟶ B') (hφ : ∀ a, QuasiIso (φ.f a)) :
    QuasiIso (totMap φ) :=
  (quasiIso_iff_coneAcyclic _).2
    (coneAcyclic_totMap φ fun a => (quasiIso_iff_coneAcyclic _).1 (hφ a))

end Staircase

section AcyclicModels

/-! ### The method of acyclic models

A functor `F` to chain complexes of modules is *free on models* if each `F_n(X)` has a basis
indexed by pairs `(j, g : M_j ⟶ X)`, given by pushing forward fixed generators `ι_j`. Natural
transformations out of such an `F` are determined by their values on the generators; this
allows inductive constructions of natural chain maps and natural chain homotopies into a
functor `G` that is acyclic on the models. -/

variable {R : Type u} [CommRing R] {C : Type*} [Category.{u} C]
  {F G : C ⥤ ChainComplex (ModuleCat.{u} R) ℕ}

variable (F) in
/-- Freeness of a functor to chain complexes on a family of models. -/
structure FreeModels where
  /-- the indices of the models in degree `n` -/
  J : ℕ → Type
  /-- the models in degree `n` -/
  M : ∀ n, J n → C
  /-- the generators -/
  ι : ∀ n (j : J n), (F.obj (M n j)).X n
  /-- the basis of `F_n(X)` -/
  basis : ∀ n (X : C), Module.Basis (Σ j : J n, (M n j ⟶ X)) R ((F.obj X).X n)
  basis_apply : ∀ n (X : C) (j : J n) (g : M n j ⟶ X),
    basis n X ⟨j, g⟩ = ((F.map g).f n).hom (ι n j)

namespace FreeModels

variable (hF : FreeModels F)

variable (G) in
/-- The natural extension of values on generators. -/
noncomputable def extend (n m : ℕ) (c : ∀ j : hF.J n, (G.obj (hF.M n j)).X m) (X : C) :
    (F.obj X).X n →ₗ[R] (G.obj X).X m :=
  (hF.basis n X).constr R fun jg => ((G.map jg.2).f m).hom (c jg.1)

theorem extend_map_ι (n m : ℕ) (c : ∀ j : hF.J n, (G.obj (hF.M n j)).X m) {X : C}
    (j : hF.J n) (g : hF.M n j ⟶ X) :
    hF.extend G n m c X (((F.map g).f n).hom (hF.ι n j)) = ((G.map g).f m).hom (c j) := by
  rw [← hF.basis_apply, extend, Module.Basis.constr_basis]

theorem extend_ι (n m : ℕ) (c : ∀ j : hF.J n, (G.obj (hF.M n j)).X m) (j : hF.J n) :
    hF.extend G n m c (hF.M n j) (hF.ι n j) = c j := by
  have h := hF.extend_map_ι n m c j (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, HomologicalComplex.id_f, ModuleCat.id_apply] at h
  exact h

theorem extend_natural (n m : ℕ) (c : ∀ j : hF.J n, (G.obj (hF.M n j)).X m) {X Y : C}
    (h : X ⟶ Y) (x : (F.obj X).X n) :
    hF.extend G n m c Y (((F.map h).f n).hom x) =
      ((G.map h).f m).hom (hF.extend G n m c X x) := by
  have : (hF.extend G n m c Y).comp ((F.map h).f n).hom =
      ((G.map h).f m).hom.comp (hF.extend G n m c X) := by
    refine (hF.basis n X).ext fun jg => ?_
    obtain ⟨j, g⟩ := jg
    simp only [LinearMap.comp_apply, hF.basis_apply]
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← CategoryTheory.Functor.map_comp,
      extend_map_ι, extend_map_ι, CategoryTheory.Functor.map_comp, HomologicalComplex.comp_f,
      ModuleCat.comp_apply]
  exact LinearMap.congr_fun this x

theorem eq_extend (n m : ℕ) (T : ∀ X : C, (F.obj X).X n →ₗ[R] (G.obj X).X m)
    (hT : ∀ (X Y : C) (h : X ⟶ Y) (x : (F.obj X).X n),
      T Y (((F.map h).f n).hom x) = ((G.map h).f m).hom (T X x)) (X : C) :
    T X = hF.extend G n m (fun j => T _ (hF.ι n j)) X := by
  refine (hF.basis n X).ext fun jg => ?_
  obtain ⟨j, g⟩ := jg
  rw [hF.basis_apply, extend_map_ι, hT]

theorem extend_zero (n m : ℕ) (X : C) : hF.extend G n m (fun _ => 0) X = 0 := by
  refine (hF.basis n X).ext fun jg => ?_
  obtain ⟨j, g⟩ := jg
  rw [hF.basis_apply, extend_map_ι, map_zero, LinearMap.zero_apply]

end FreeModels

/-- A chosen preimage under the differential, when one exists. -/
noncomputable def dPre {K : ChainComplex (ModuleCat.{u} R) ℕ} (n : ℕ) (z : K.X n) : K.X (n + 1) :=
  open Classical in
  if h : ∃ c : K.X (n + 1), (K.d (n + 1) n).hom c = z then h.choose else 0

theorem dPre_spec {K : ChainComplex (ModuleCat.{u} R) ℕ} (n : ℕ) (z : K.X n)
    (h : ∃ c : K.X (n + 1), (K.d (n + 1) n).hom c = z) : (K.d (n + 1) n).hom (dPre n z) = z := by
  simp only [dPre, h, ↓reduceDIte]
  exact h.choose_spec

namespace FreeModels

variable (hF : FreeModels F)

section Existence

variable (G) (φ0 : ∀ X : C, (F.obj X).X 0 →ₗ[R] (G.obj X).X 0)

/-- The inductively chosen values on generators of a natural chain map. -/
noncomputable def chainGen : (n : ℕ) → ∀ j : hF.J n, (G.obj (hF.M n j)).X n
  | 0, j => φ0 _ (hF.ι 0 j)
  | n + 1, j => dPre n (hF.extend G n n (chainGen n) (hF.M (n + 1) j)
      (((F.obj _).d (n + 1) n).hom (hF.ι (n + 1) j)))

variable {G}

theorem chainGen_comm
    (hφ0 : ∀ (X Y : C) (h : X ⟶ Y) (x : (F.obj X).X 0),
      φ0 Y (((F.map h).f 0).hom x) = ((G.map h).f 0).hom (φ0 X x))
    (h1 : ∀ j : hF.J 1, ∃ c : (G.obj (hF.M 1 j)).X 1,
      ((G.obj _).d 1 0).hom c = φ0 _ (((F.obj _).d 1 0).hom (hF.ι 1 j)))
    (hacyc : ∀ (n : ℕ) (j : hF.J (n + 2)) (z : (G.obj (hF.M (n + 2) j)).X (n + 1)),
      (∀ k, ((G.obj _).d (n + 1) k).hom z = 0) →
        ∃ c : (G.obj (hF.M (n + 2) j)).X (n + 2), ((G.obj _).d (n + 2) (n + 1)).hom c = z) :
    ∀ (n : ℕ) (X : C) (x : (F.obj X).X (n + 1)),
      ((G.obj X).d (n + 1) n).hom (hF.extend G (n + 1) (n + 1) (hF.chainGen G φ0 (n + 1)) X x) =
        hF.extend G n n (hF.chainGen G φ0 n) X (((F.obj X).d (n + 1) n).hom x) := by
  intro n
  induction n with
  | zero =>
    intro X x
    have key : ∀ X, hF.extend G 0 0 (hF.chainGen G φ0 0) X = φ0 X := fun X =>
      (hF.eq_extend 0 0 φ0 hφ0 X).symm
    have : ((G.obj X).d 1 0).hom.comp (hF.extend G 1 1 (hF.chainGen G φ0 1) X) =
        (hF.extend G 0 0 (hF.chainGen G φ0 0) X).comp ((F.obj X).d 1 0).hom := by
      refine (hF.basis 1 X).ext fun jg => ?_
      obtain ⟨j, g⟩ := jg
      simp only [LinearMap.comp_apply, hF.basis_apply, extend_map_ι]
      rw [← hom_comm_apply (G.map g), ← hom_comm_apply (F.map g), extend_natural]
      congr 1
      change ((G.obj _).d 1 0).hom (dPre 0 _) = _
      rw [dPre_spec, key]
      obtain ⟨c, hc⟩ := h1 j
      exact ⟨c, by rw [hc, key]⟩
    exact LinearMap.congr_fun this x
  | succ m ih =>
    intro X x
    have : ((G.obj X).d (m + 2) (m + 1)).hom.comp
          (hF.extend G (m + 2) (m + 2) (hF.chainGen G φ0 (m + 2)) X) =
        (hF.extend G (m + 1) (m + 1) (hF.chainGen G φ0 (m + 1)) X).comp
          ((F.obj X).d (m + 2) (m + 1)).hom := by
      refine (hF.basis (m + 2) X).ext fun jg => ?_
      obtain ⟨j, g⟩ := jg
      simp only [LinearMap.comp_apply, hF.basis_apply, extend_map_ι]
      rw [← hom_comm_apply (G.map g), ← hom_comm_apply (F.map g), extend_natural]
      congr 1
      change ((G.obj _).d (m + 2) (m + 1)).hom (dPre (m + 1) _) = _
      rw [dPre_spec]
      apply hacyc m j
      intro k
      by_cases hk : k + 1 = m + 1
      · obtain rfl : k = m := by omega
        rw [ih, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
        simp
      · rw [(G.obj _).shape (m + 1) k (fun h => hk h)]; rfl
    exact LinearMap.congr_fun this x

/-- The natural chain map constructed by acyclic models. -/
noncomputable def natTrans
    (hφ0 : ∀ (X Y : C) (h : X ⟶ Y) (x : (F.obj X).X 0),
      φ0 Y (((F.map h).f 0).hom x) = ((G.map h).f 0).hom (φ0 X x))
    (h1 : ∀ j : hF.J 1, ∃ c : (G.obj (hF.M 1 j)).X 1,
      ((G.obj _).d 1 0).hom c = φ0 _ (((F.obj _).d 1 0).hom (hF.ι 1 j)))
    (hacyc : ∀ (n : ℕ) (j : hF.J (n + 2)) (z : (G.obj (hF.M (n + 2) j)).X (n + 1)),
      (∀ k, ((G.obj _).d (n + 1) k).hom z = 0) →
        ∃ c : (G.obj (hF.M (n + 2) j)).X (n + 2), ((G.obj _).d (n + 2) (n + 1)).hom c = z) :
    F ⟶ G where
  app X :=
    { f n := ModuleCat.ofHom (hF.extend G n n (hF.chainGen G φ0 n) X)
      comm' i j hij := by
        simp only [ComplexShape.down_Rel] at hij
        subst hij
        ext x
        change ((G.obj X).d (j + 1) j).hom (hF.extend G (j + 1) (j + 1) _ X x) =
          hF.extend G j j _ X (((F.obj X).d (j + 1) j).hom x)
        exact hF.chainGen_comm φ0 hφ0 h1 hacyc j X x }
  naturality X Y h := by
    ext n x
    exact hF.extend_natural n n _ h x

theorem natTrans_app_f_zero
    (hφ0 : ∀ (X Y : C) (h : X ⟶ Y) (x : (F.obj X).X 0),
      φ0 Y (((F.map h).f 0).hom x) = ((G.map h).f 0).hom (φ0 X x))
    (h1 : ∀ j : hF.J 1, ∃ c : (G.obj (hF.M 1 j)).X 1,
      ((G.obj _).d 1 0).hom c = φ0 _ (((F.obj _).d 1 0).hom (hF.ι 1 j)))
    (hacyc : ∀ (n : ℕ) (j : hF.J (n + 2)) (z : (G.obj (hF.M (n + 2) j)).X (n + 1)),
      (∀ k, ((G.obj _).d (n + 1) k).hom z = 0) →
        ∃ c : (G.obj (hF.M (n + 2) j)).X (n + 2), ((G.obj _).d (n + 2) (n + 1)).hom c = z)
    (X : C) (x : (F.obj X).X 0) :
    (((hF.natTrans φ0 hφ0 h1 hacyc).app X).f 0).hom x = φ0 X x := by
  change hF.extend G 0 0 (hF.chainGen G φ0 0) X x = φ0 X x
  exact (LinearMap.congr_fun (hF.eq_extend 0 0 φ0 hφ0 X) x).symm

end Existence

section HomotopyUniqueness

variable (α β : F ⟶ G)

/-- The difference of two natural chain maps, degreewise. -/
noncomputable def diffMap (n : ℕ) (X : C) : (F.obj X).X n →ₗ[R] (G.obj X).X n :=
  ((α.app X).f n).hom - ((β.app X).f n).hom

theorem diffMap_natural (n : ℕ) {X Y : C} (h : X ⟶ Y) (x : (F.obj X).X n) :
    diffMap α β n Y (((F.map h).f n).hom x) = ((G.map h).f n).hom (diffMap α β n X x) := by
  simp only [diffMap, LinearMap.sub_apply, map_sub]
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, α.naturality, β.naturality]
  rfl

theorem diffMap_d (n m : ℕ) (X : C) (x : (F.obj X).X n) :
    diffMap α β m X (((F.obj X).d n m).hom x) = ((G.obj X).d n m).hom (diffMap α β n X x) := by
  simp only [diffMap, LinearMap.sub_apply, map_sub, hom_comm_apply]

/-- The inductively chosen values on generators of a natural chain homotopy. -/
noncomputable def homotopyGen : (n : ℕ) → ∀ j : hF.J n, (G.obj (hF.M n j)).X (n + 1)
  | 0, _ => 0
  | n + 1, j => dPre (n + 1) (diffMap α β (n + 1) _ (hF.ι (n + 1) j) -
      hF.extend G n (n + 1) (homotopyGen n) (hF.M (n + 1) j)
        (((F.obj _).d (n + 1) n).hom (hF.ι (n + 1) j)))

theorem homotopyGen_spec
    (h0 : ∀ (X : C) (x : (F.obj X).X 0), ((α.app X).f 0).hom x = ((β.app X).f 0).hom x)
    (hacyc : ∀ (n : ℕ) (j : hF.J (n + 1)) (z : (G.obj (hF.M (n + 1) j)).X (n + 1)),
      (∀ k, ((G.obj _).d (n + 1) k).hom z = 0) →
        ∃ c : (G.obj (hF.M (n + 1) j)).X (n + 2), ((G.obj _).d (n + 2) (n + 1)).hom c = z) :
    ∀ (n : ℕ) (X : C) (x : (F.obj X).X (n + 1)),
      diffMap α β (n + 1) X x =
        ((G.obj X).d (n + 2) (n + 1)).hom
            (hF.extend G (n + 1) (n + 2) (hF.homotopyGen α β (n + 1)) X x) +
          hF.extend G n (n + 1) (hF.homotopyGen α β n) X (((F.obj X).d (n + 1) n).hom x) := by
  have hz : ∀ X x, hF.extend G 0 1 (hF.homotopyGen α β 0) X x = 0 := fun X x => by
    change hF.extend G 0 1 (fun _ => 0) X x = 0
    rw [hF.extend_zero]; rfl
  intro n
  induction n with
  | zero =>
    intro X x
    have : diffMap α β 1 X = ((G.obj X).d 2 1).hom.comp
          (hF.extend G 1 2 (hF.homotopyGen α β 1) X) +
        (hF.extend G 0 1 (hF.homotopyGen α β 0) X).comp ((F.obj X).d 1 0).hom := by
      refine (hF.basis 1 X).ext fun jg => ?_
      obtain ⟨j, g⟩ := jg
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hF.basis_apply, extend_map_ι]
      rw [← hom_comm_apply (G.map g), ← hom_comm_apply (F.map g), extend_natural, ← map_add,
        diffMap_natural]
      congr 1
      change _ = ((G.obj _).d 2 1).hom (dPre 1 _) + _
      rw [dPre_spec]
      · abel
      apply hacyc 0 j
      intro k
      rw [map_sub, ← diffMap_d, hz]
      by_cases hk : k = 0
      · subst hk
        simp [diffMap, h0]
      · rw [(F.obj _).shape 1 k (fun h => hk (by simp at h; omega))]
        simp
    exact LinearMap.congr_fun this x
  | succ m ih =>
    intro X x
    have : diffMap α β (m + 2) X = ((G.obj X).d (m + 3) (m + 2)).hom.comp
          (hF.extend G (m + 2) (m + 3) (hF.homotopyGen α β (m + 2)) X) +
        (hF.extend G (m + 1) (m + 2) (hF.homotopyGen α β (m + 1)) X).comp
          ((F.obj X).d (m + 2) (m + 1)).hom := by
      refine (hF.basis (m + 2) X).ext fun jg => ?_
      obtain ⟨j, g⟩ := jg
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hF.basis_apply, extend_map_ι]
      rw [← hom_comm_apply (G.map g), ← hom_comm_apply (F.map g), extend_natural, ← map_add,
        diffMap_natural]
      congr 1
      change _ = ((G.obj _).d (m + 3) (m + 2)).hom (dPre (m + 2) _) + _
      rw [dPre_spec]
      · abel
      apply hacyc (m + 1) j
      intro k
      by_cases hk : k = m + 1
      · subst hk
        rw [map_sub, ← diffMap_d, ih, ← ModuleCat.comp_apply (f := (F.obj _).d _ _),
          HomologicalComplex.d_comp_d]
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, add_zero]
        exact sub_self _
      · rw [(G.obj _).shape (m + 2) k (fun h => hk (by simp at h; omega))]
        simp
    exact LinearMap.congr_fun this x

/-- Two natural chain maps out of a functor free on models which agree in degree `0` are
chain homotopic, provided the target is acyclic in positive degrees on the models. -/
noncomputable def homotopy
    (h0 : ∀ (X : C) (x : (F.obj X).X 0), ((α.app X).f 0).hom x = ((β.app X).f 0).hom x)
    (hacyc : ∀ (n : ℕ) (j : hF.J (n + 1)) (z : (G.obj (hF.M (n + 1) j)).X (n + 1)),
      (∀ k, ((G.obj _).d (n + 1) k).hom z = 0) →
        ∃ c : (G.obj (hF.M (n + 1) j)).X (n + 2), ((G.obj _).d (n + 2) (n + 1)).hom c = z)
    (X : C) : Homotopy (α.app X) (β.app X) := by
  let hom : ∀ i j, (ComplexShape.down ℕ).Rel j i → ((F.obj X).X i ⟶ (G.obj X).X j) :=
    fun i j hij => ModuleCat.ofHom (hF.extend G i (i + 1) (hF.homotopyGen α β i) X) ≫
      eqToHom (congrArg (G.obj X).X hij)
  have heq : α.app X - β.app X = Homotopy.nullHomotopicMap' hom := by
    ext n x
    cases n with
    | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (show (ComplexShape.down ℕ).Rel 1 0 by
        simp) (fun l hl => by simp at hl)]
      change diffMap α β 0 X x = _
      simp only [hom, eqToHom_refl, Category.comp_id, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_ofHom]
      change diffMap α β 0 X x = ((G.obj X).d 1 0).hom
        (hF.extend G 0 1 (fun _ => 0) X x)
      rw [hF.extend_zero]
      simp [diffMap, h0]
    | succ n =>
      rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) by simp)
        (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)]
      change diffMap α β (n + 1) X x = _
      simp only [hom, eqToHom_refl, Category.comp_id, ModuleCat.hom_add, ModuleCat.hom_comp,
        LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_ofHom]
      exact (hF.homotopyGen_spec α β h0 hacyc n X x).trans (add_comm _ _)
  exact Homotopy.equivSubZero.symm ((Homotopy.ofEq heq).trans (Homotopy.nullHomotopy' hom))

end HomotopyUniqueness

end FreeModels

end AcyclicModels

section Bisimplex

/-! ### Representable bisimplicial sets

A bisimplicial set is a simplicial object in simplicial sets; `X.obj (op ⦋a⦌)` is the inner
simplicial set in outer degree `a`. -/

open SSet

/-- The standard simplex `Δ[a]` in the universe `u`. -/
abbrev ΔU (a : ℕ) : SSet.{u} := SSet.stdSimplex.{u}.obj ⦋a⦌

/-- The column `m` of the representable bisimplicial set `Δ[a] ⊠ Δ[b]`. -/
abbrev bisimplexCol (a b : ℕ) (m : SimplexCategoryᵒᵖ) : SSet.{u} where
  obj k := (ΔU.{u} a).obj m × (ΔU.{u} b).obj k
  map θ := ↾fun st => (st.1, (ΔU b).map θ st.2)
  map_id k := by
    ext st : 3
    exact Prod.ext rfl ((ΔU b).map_id_apply _ st.2)
  map_comp θ θ' := by
    ext st : 3
    exact Prod.ext rfl ((ΔU b).map_comp_apply θ θ' st.2)

/-- The representable bisimplicial set `Δ[a] ⊠ Δ[b]`, with `(m, k)`-simplices
`Δ[a]_m × Δ[b]_k`. -/
abbrev bisimplex (a b : ℕ) : SimplicialObject SSet.{u} where
  obj m := bisimplexCol a b m
  map θ :=
    { app k := ↾fun st => ((ΔU a).map θ st.1, st.2)
      naturality k k' θ' := by ext st : 3; rfl }
  map_id m := by
    ext k st : 4
    exact Prod.ext ((ΔU a).map_id_apply _ st.1) rfl
  map_comp θ θ' := by
    ext k st : 4
    exact Prod.ext ((ΔU a).map_comp_apply θ θ' st.1) rfl

/-- The universal simplex of `Δ[a] ⊠ Δ[b]` in bidegree `(a, b)`. -/
def bisimplexι (a b : ℕ) : ((bisimplex.{u} a b).obj (op ⦋a⦌)).obj (op ⦋b⦌) :=
  (stdSimplex.objEquiv.symm (𝟙 _), stdSimplex.objEquiv.symm (𝟙 _))

/-- The simplicial operator `X(f, g)` applied to a bisimplex. -/
def biop (X : SimplicialObject SSet.{u}) {a b : ℕ} {m k : SimplexCategoryᵒᵖ}
    (f : op ⦋a⦌ ⟶ m) (g : op ⦋b⦌ ⟶ k) (x : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) :
    (X.obj m).obj k :=
  (X.obj m).map g ((X.map f).app (op ⦋b⦌) x)

theorem biop_comp_left (X : SimplicialObject SSet.{u}) {a b : ℕ} {m m' k : SimplexCategoryᵒᵖ}
    (f : op ⦋a⦌ ⟶ m) (θ : m ⟶ m') (g : op ⦋b⦌ ⟶ k) (x : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) :
    biop X (f ≫ θ) g x = (X.map θ).app k (biop X f g x) := by
  simp only [biop]
  rw [NatTrans.naturality_apply, CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  rfl

theorem biop_comp_right (X : SimplicialObject SSet.{u}) {a b : ℕ} {m k k' : SimplexCategoryᵒᵖ}
    (f : op ⦋a⦌ ⟶ m) (g : op ⦋b⦌ ⟶ k) (θ : k ⟶ k') (x : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) :
    biop X f (g ≫ θ) x = (X.obj m).map θ (biop X f g x) := by
  simp only [biop]
  rw [CategoryTheory.Functor.map_comp_apply]

/-- The map `Δ[a] ⊠ Δ[b] ⟶ X` classifying a bisimplex `x`. -/
def yo {X : SimplicialObject SSet.{u}} {a b : ℕ} (x : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) :
    bisimplex a b ⟶ X where
  app m :=
    { app k := ↾fun st => biop X (stdSimplex.objEquiv st.1).op (stdSimplex.objEquiv st.2).op x
      naturality k k' θ := by
        ext st : 3
        exact biop_comp_right X (stdSimplex.objEquiv st.1).op (stdSimplex.objEquiv st.2).op θ x }
  naturality m m' θ := by
    ext k st : 4
    exact biop_comp_left X (stdSimplex.objEquiv st.1).op θ (stdSimplex.objEquiv st.2).op x

theorem yo_app_apply {X : SimplicialObject SSet.{u}} {a b : ℕ}
    (x : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) (m k : SimplexCategoryᵒᵖ)
    (st : ((bisimplex.{u} a b).obj m).obj k) :
    ((yo x).app m).app k st =
      biop X (stdSimplex.objEquiv st.1).op (stdSimplex.objEquiv st.2).op x := rfl

theorem yo_ι {X : SimplicialObject SSet.{u}} {a b : ℕ} (x : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) :
    ((yo x).app (op ⦋a⦌)).app (op ⦋b⦌) (bisimplexι a b) = x := by
  rw [yo_app_apply]
  change (X.obj _).map (𝟙 _) ((X.map (𝟙 _)).app (op ⦋b⦌) x) = x
  simp

theorem bisimplex_eq_op (a b : ℕ) (m k : SimplexCategoryᵒᵖ)
    (st : ((bisimplex.{u} a b).obj m).obj k) :
    st = biop (bisimplex a b) (stdSimplex.objEquiv st.1).op (stdSimplex.objEquiv st.2).op
      (bisimplexι a b) := by
  obtain ⟨s, t⟩ := st
  change (s, t) = ((ΔU a).map _ (stdSimplex.objEquiv.symm (𝟙 _)),
    (ΔU b).map _ (stdSimplex.objEquiv.symm (𝟙 _)))
  rw [stdSimplex.map_objEquiv_symm, stdSimplex.map_objEquiv_symm]
  simp

theorem biop_natural {X Y : SimplicialObject SSet.{u}} (h : X ⟶ Y) {a b : ℕ}
    {m k : SimplexCategoryᵒᵖ} (f : op ⦋a⦌ ⟶ m) (g : op ⦋b⦌ ⟶ k)
    (x : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) :
    (h.app m).app k (biop X f g x) = biop Y f g ((h.app _).app _ x) := by
  simp only [biop]
  rw [NatTrans.naturality_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    h.naturality]

theorem eq_yo {X : SimplicialObject SSet.{u}} {a b : ℕ} (h : bisimplex a b ⟶ X) :
    h = yo ((h.app (op ⦋a⦌)).app (op ⦋b⦌) (bisimplexι a b)) := by
  ext m k st : 5
  conv_lhs => rw [bisimplex_eq_op a b m k st]
  exact biop_natural h (stdSimplex.objEquiv st.1).op (stdSimplex.objEquiv st.2).op
    (bisimplexι a b)

/-- The Yoneda bijection for representable bisimplicial sets. -/
def yoEquiv (X : SimplicialObject SSet.{u}) (a b : ℕ) :
    (bisimplex a b ⟶ X) ≃ (X.obj (op ⦋a⦌)).obj (op ⦋b⦌) where
  toFun h := (h.app (op ⦋a⦌)).app (op ⦋b⦌) (bisimplexι a b)
  invFun x := yo x
  left_inv h := (eq_yo h).symm
  right_inv x := yo_ι x

end Bisimplex

section Functors

variable (R : Type u) [CommRing R]

/-- Unnormalized simplicial chains with coefficients in `R`. -/
noncomputable abbrev chainsF : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The bicomplex `D_{a,b} = R[X_{a,b}]` of a bisimplicial set, with the alternating face
differentials: horizontal (outer) as the bicomplex differential, vertical (inner) inside the
columns `C_*(X_{a,•}; R)`. -/
noncomputable def bicomplexFunctor : SimplicialObject SSet.{u} ⥤
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (SimplicialObject.whiskering _ _).obj (chainsF R) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _

/-- The total complex as a functor on bicomplexes. -/
noncomputable def totFunctor : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj := tot
  map := totMap
  map_id _ := totMap_id
  map_comp := totMap_comp

/-- The total complex of the bicomplex of a bisimplicial set. -/
noncomputable def totChains : SimplicialObject SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  bicomplexFunctor R ⋙ totFunctor R

/-- The diagonal of a bisimplicial set. -/
def diagFunctor : SimplicialObject SSet.{u} ⥤ SSet.{u} where
  obj X :=
    { obj n := (X.obj n).obj n
      map θ := (X.map θ).app _ ≫ (X.obj _).map θ
      map_id n := by
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
      map_comp θ θ' := by
        simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
        rw [← Category.assoc ((X.map θ').app _), ← NatTrans.naturality, Category.assoc] }
  map f :=
    { app n := (f.app n).app n
      naturality n n' θ := by
        simp only [Category.assoc]
        rw [NatTrans.naturality, ← Category.assoc, ← NatTrans.comp_app, f.naturality,
          NatTrans.comp_app, Category.assoc] }

/-- Unnormalized chains of the diagonal. -/
noncomputable def diagChains : SimplicialObject SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  diagFunctor ⋙ chainsF R

variable {R}

theorem uchain_d (Z : SSet.{u}) (n : ℕ) (x : Z _⦋n + 1⦌) :
    ((Z.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom (uchain R x) =
      ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • uchain R (Z.δ i x) := by
  rw [uchain, ← ModuleCat.comp_apply, SSet.ιChainComplex_d]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]
  simp

theorem bicomplex_dh_uchain (X : SimplicialObject SSet.{u}) (a b : ℕ)
    (x : (X.obj (op ⦋a + 1⦌)).obj (op ⦋b⦌)) :
    ((((bicomplexFunctor R).obj X).d (a + 1) a).f b).hom (uchain R x) =
      ∑ i : Fin (a + 2), ((-1 : R) ^ (i : ℕ)) • uchain R ((X.δ i).app (op ⦋b⦌) x) := by
  change ((((AlgebraicTopology.AlternatingFaceMapComplex.obj (X ⋙ chainsF R)).d
    (a + 1) a)).f b).hom (uchain R x) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  rw [← HomologicalComplex.eval_map, Functor.map_sum]
  simp only [HomologicalComplex.eval_map, HomologicalComplex.zsmul_f_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  exact uchain_map R (X.δ i) x

theorem bicomplex_map_f (X Y : SimplicialObject SSet.{u}) (f : X ⟶ Y) (a : ℕ) :
    ((bicomplexFunctor R).map f).f a = SSet.chainComplexMap (f.app (op ⦋a⦌)) (ModuleCat.of R R) :=
  rfl

end Functors

section Freeness

variable {R : Type u} [CommRing R]

theorem uchainBasis_apply (Z : SSet.{u}) (k : ℕ) (x : Z _⦋k⦌) :
    uchainBasis R Z k x = uchain R x := by
  simp [uchainBasis]

theorem diagChains_map_uchain {X Y : SimplicialObject SSet.{u}} (g : X ⟶ Y) (n : ℕ)
    (x : (diagFunctor.obj X) _⦋n⦌) :
    (((diagChains R).map g).f n).hom (uchain R x) =
      uchain R (((g.app (op ⦋n⦌)).app (op ⦋n⦌)) x) :=
  uchain_map R (diagFunctor.map g) x

/-- The Yoneda bijection, with target the simplices of the diagonal. -/
def diagYoEquiv (X : SimplicialObject SSet.{u}) (n : ℕ) :
    (Σ _ : Unit, (bisimplex n n ⟶ X)) ≃ (diagFunctor.obj X) _⦋n⦌ :=
  (Equiv.uniqueSigma (fun _ : Unit => bisimplex n n ⟶ X)).trans (yoEquiv X n n)

/-- Chains on the diagonal are free on the models `Δ[n] ⊠ Δ[n]`. -/
noncomputable def diagFree : FreeModels (diagChains R) where
  J _ := Unit
  M n _ := bisimplex n n
  ι n _ := uchain R (show (diagFunctor.obj (bisimplex.{u} n n)) _⦋n⦌ from bisimplexι n n)
  basis n X := (uchainBasis R (diagFunctor.obj X) n).reindex (diagYoEquiv X n).symm
  basis_apply n X j g := by
    erw [Module.Basis.reindex_apply, uchainBasis_apply, diagChains_map_uchain]
    rfl

instance finite_anti (n : ℕ) : Finite (Anti n) :=
  Finite.of_injective (fun p : Anti n => (⟨p.1.1, by have := p.2; omega⟩ : Fin (n + 1)))
    (fun p q h => by
      have h1 : p.1.1 = q.1.1 := congrArg Fin.val h
      have h2 := p.2
      have h3 := q.2
      exact Subtype.ext (Prod.ext h1 (by omega)))

noncomputable instance (n : ℕ) : Fintype (Anti n) := Fintype.ofFinite _

theorem totChains_map_f_apply {X Y : SimplicialObject SSet.{u}} (g : X ⟶ Y) (n : ℕ)
    (x : TotX ((bicomplexFunctor R).obj X) n) (p : Anti n) :
    (((totChains R).map g).f n).hom x p =
      ((SSet.chainComplexMap (g.app (op ⦋p.1.1⦌)) (ModuleCat.of R R)).f p.1.2).hom (x p) :=
  rfl

/-- The total complex of a bisimplicial set is free on the models `Δ[a] ⊠ Δ[b]`. -/
noncomputable def totFree : FreeModels (totChains R) where
  J n := Anti n
  M n p := bisimplex p.1.1 p.1.2
  ι n p := (Pi.single p (uchain R (bisimplexι p.1.1 p.1.2)) :
    TotX ((bicomplexFunctor R).obj (bisimplex p.1.1 p.1.2)) n)
  basis n X := (Pi.basis fun p : Anti n => uchainBasis R (X.obj (op ⦋p.1.1⦌)) p.1.2).reindex
    (Equiv.sigmaCongrRight fun p => (yoEquiv X p.1.1 p.1.2).symm)
  basis_apply n X p g := by
    erw [Module.Basis.reindex_apply, Pi.basis_apply]
    funext q
    rw [totChains_map_f_apply]
    by_cases hq : q = p
    · subst hq
      erw [Pi.single_eq_same, Pi.single_eq_same]
      exact (uchainBasis_apply _ _ _).trans (uchain_map R (g.app _) (bisimplexι _ _)).symm
    · erw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq, map_zero]

end Freeness

section PosAcyclic

variable {R : Type u} [CommRing R]

/-- Every cycle of positive degree is a boundary. -/
def PosAcyclic (K : ChainComplex (ModuleCat.{u} R) ℕ) : Prop :=
  ∀ (n : ℕ) (z : K.X (n + 1)), (∀ k, (K.d (n + 1) k).hom z = 0) →
    ∃ c : K.X (n + 2), (K.d (n + 2) (n + 1)).hom c = z

theorem posAcyclic_of_exactAt (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (h : ∀ n, K.ExactAt (n + 1)) : PosAcyclic K := by
  intro n z hz
  have := h n
  rw [HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at this
  exact this z (hz n)

theorem posAcyclic_of_quasiIso {K L : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L)
    [hφ : QuasiIso φ] (hL : PosAcyclic L) : PosAcyclic K := by
  intro n z hz
  have hinj := ((quasiIso_iff_elementwise φ).1 hφ (n + 1)).2
  have hz' : (L.d (n + 1) n).hom ((φ.f (n + 1)).hom z) = 0 := by
    rw [← hom_comm_apply, hz n, map_zero]
  obtain ⟨c, hc⟩ := hL n _ (fun k => by
    by_cases hk : k + 1 = n + 1
    · obtain rfl : k = n := by omega
      exact hz'
    · rw [L.shape (n + 1) k (fun h => hk h)]; rfl)
  obtain ⟨v, hv⟩ := hinj z (hz _) c hc.symm
  exact ⟨v, hv.symm⟩

open SimplicialObject.Augmented in
/-- An augmented simplicial set with an extra degeneracy has positively acyclic chains. -/
theorem posAcyclic_of_extraDegeneracy (A : SSet.Augmented.{u}) (ed : ExtraDegeneracy A) :
    PosAcyclic (SSet.chainComplex (A.left : SSet.{u}) (ModuleCat.of R R)) := by
  let e := (ed.map (sigmaConst.obj (ModuleCat.of R R))).homotopyEquiv
  apply posAcyclic_of_exactAt
  intro n
  exact (exactAt_iff_of_quasiIsoAt e.hom (n + 1)).2
    (HomologicalComplex.exactAt_single_obj _ _ _ _ (by simp))

end PosAcyclic

section AugmentedProducts

open SimplicialObject.Augmented

/-- The levelwise product of two augmented simplicial sets. -/
def augProd (A B : SSet.Augmented.{u}) : SSet.Augmented.{u} where
  left :=
    { obj n := A.left.obj n × B.left.obj n
      map θ := ↾fun p => (A.left.map θ p.1, B.left.map θ p.2)
      map_id n := by
        ext p : 3
        exact Prod.ext (A.left.map_id_apply _ p.1) (B.left.map_id_apply _ p.2)
      map_comp θ θ' := by
        ext p : 3
        exact Prod.ext (A.left.map_comp_apply θ θ' p.1) (B.left.map_comp_apply θ θ' p.2) }
  right := A.right × B.right
  hom :=
    { app n := ↾fun p => (A.hom.app n p.1, B.hom.app n p.2)
      naturality n n' θ := by
        ext p : 3
        refine Prod.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (A.hom.naturality θ) p.1
        · exact ConcreteCategory.congr_hom (B.hom.naturality θ) p.2 }

/-- Extra degeneracies of the factors give one of the product. -/
def augProdExtraDegeneracy {A B : SSet.Augmented.{u}} (edA : ExtraDegeneracy A)
    (edB : ExtraDegeneracy B) : ExtraDegeneracy (augProd A B) where
  s' := ↾fun p => (edA.s' p.1, edB.s' p.2)
  s n := ↾fun p => (edA.s n p.1, edB.s n p.2)
  s'_comp_ε := by
    ext p : 3
    refine Prod.ext ?_ ?_
    · show A.hom.app (op ⦋0⦌) (edA.s' p.1) = p.1
      exact ConcreteCategory.congr_hom edA.s'_comp_ε p.1
    · show B.hom.app (op ⦋0⦌) (edB.s' p.2) = p.2
      exact ConcreteCategory.congr_hom edB.s'_comp_ε p.2
  s₀_comp_δ₁ := by
    ext p : 3
    refine Prod.ext ?_ ?_
    · show A.left.δ 1 (edA.s 0 p.1) = edA.s' (A.hom.app (op ⦋0⦌) p.1)
      exact ConcreteCategory.congr_hom edA.s₀_comp_δ₁ p.1
    · show B.left.δ 1 (edB.s 0 p.2) = edB.s' (B.hom.app (op ⦋0⦌) p.2)
      exact ConcreteCategory.congr_hom edB.s₀_comp_δ₁ p.2
  s_comp_δ₀ n := by
    ext p : 3
    refine Prod.ext ?_ ?_
    · show A.left.δ 0 (edA.s n p.1) = p.1
      exact ConcreteCategory.congr_hom (edA.s_comp_δ₀ n) p.1
    · show B.left.δ 0 (edB.s n p.2) = p.2
      exact ConcreteCategory.congr_hom (edB.s_comp_δ₀ n) p.2
  s_comp_δ n i := by
    ext p : 3
    refine Prod.ext ?_ ?_
    · show A.left.δ i.succ (edA.s (n + 1) p.1) = edA.s n (A.left.δ i p.1)
      exact ConcreteCategory.congr_hom (edA.s_comp_δ n i) p.1
    · show B.left.δ i.succ (edB.s (n + 1) p.2) = edB.s n (B.left.δ i p.2)
      exact ConcreteCategory.congr_hom (edB.s_comp_δ n i) p.2
  s_comp_σ n i := by
    ext p : 3
    refine Prod.ext ?_ ?_
    · show A.left.σ i.succ (edA.s n p.1) = edA.s (n + 1) (A.left.σ i p.1)
      exact ConcreteCategory.congr_hom (edA.s_comp_σ n i) p.1
    · show B.left.σ i.succ (edB.s n p.2) = edB.s (n + 1) (B.left.σ i p.2)
      exact ConcreteCategory.congr_hom (edB.s_comp_σ n i) p.2

/-- The augmented standard simplex `Δ[b] → pt`. -/
noncomputable abbrev stdAug (b : ℕ) : SSet.Augmented.{u} := SSet.Augmented.stdSimplex.obj ⦋b⦌

/-- The diagonal of `Δ[a] ⊠ Δ[b]`, augmented to a point. -/
noncomputable abbrev diagAug (a b : ℕ) : SSet.Augmented.{u} := augProd (stdAug a) (stdAug b)

/-- The extra degeneracy of the diagonal of `Δ[a] ⊠ Δ[b]`. -/
noncomputable def diagAugExtraDegeneracy (a b : ℕ) : ExtraDegeneracy (diagAug.{u} a b) :=
  augProdExtraDegeneracy (SSet.Augmented.StandardSimplex.extraDegeneracy ⦋a⦌)
    (SSet.Augmented.StandardSimplex.extraDegeneracy ⦋b⦌)

/-- The column `m` of `Δ[a] ⊠ Δ[b]`, augmented to the set `Δ[a]_m`. -/
noncomputable abbrev colAugObj (a b : ℕ) (m : SimplexCategoryᵒᵖ) : SSet.Augmented.{u} :=
  augProd (SimplicialObject.Augmented.const.obj ((ΔU.{u} a).obj m)) (stdAug b)

/-- The extra degeneracy of an augmented column of `Δ[a] ⊠ Δ[b]`. -/
noncomputable def colAugExtraDegeneracy (a b : ℕ) (m : SimplexCategoryᵒᵖ) :
    ExtraDegeneracy (colAugObj.{u} a b m) :=
  augProdExtraDegeneracy (ExtraDegeneracy.const _)
    (SSet.Augmented.StandardSimplex.extraDegeneracy ⦋b⦌)

/-- The augmented columns of `Δ[a] ⊠ Δ[b]`, as a simplicial object in augmented simplicial
sets. -/
noncomputable def colAug (a b : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.Augmented.{u} where
  obj m := colAugObj a b m
  map θ :=
    { left :=
        { app n := ↾fun p => ((ΔU a).map θ p.1, p.2)
          naturality n n' θ' := by ext p : 3; rfl }
      right := ↾fun p => ((ΔU a).map θ p.1, p.2)
      w := by ext n p : 4; rfl }
  map_id m := by
    refine Comma.hom_ext _ _ ?_ ?_
    · ext n p : 4
      exact Prod.ext ((ΔU a).map_id_apply _ p.1) rfl
    · ext p : 3
      exact Prod.ext ((ΔU a).map_id_apply _ p.1) rfl
  map_comp θ θ' := by
    refine Comma.hom_ext _ _ ?_ ?_
    · ext n p : 4
      exact Prod.ext ((ΔU a).map_comp_apply θ θ' p.1) rfl
    · ext p : 3
      exact Prod.ext ((ΔU a).map_comp_apply θ θ' p.1) rfl

end AugmentedProducts

section ModelAcyclicity

open SimplicialObject.Augmented AlgebraicTopology

variable {R : Type u} [CommRing R]

/-- Chains on the diagonal of `Δ[a] ⊠ Δ[b]` are positively acyclic. -/
theorem posAcyclic_diagChains_bisimplex (a b : ℕ) :
    PosAcyclic ((diagChains R).obj (bisimplex.{u} a b)) :=
  posAcyclic_of_extraDegeneracy (diagAug a b) (diagAugExtraDegeneracy a b)

theorem single₀_d_f_zero (V : SimplicialObject (ModuleCat.{u} R)) (m : ℕ) :
    (((alternatingFaceMapComplex (ChainComplex (ModuleCat.{u} R) ℕ)).obj
        (V ⋙ ChainComplex.single₀ (ModuleCat.{u} R))).d (m + 1) m).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (V _⦋m + 1⦌)).hom ≫
        ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj V).d (m + 1) m ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (V _⦋m⦌)).inv := by
  rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d]
  simp only [AlternatingFaceMapComplex.objD]
  rw [← HomologicalComplex.eval_map, Functor.map_sum]
  simp only [HomologicalComplex.eval_map, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

/-- The total complex of a bicomplex concentrated in row `0` is positively acyclic when the
row is. -/
theorem posAcyclic_tot_single₀ (V : SimplicialObject (ModuleCat.{u} R))
    (hV : PosAcyclic ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj V)) :
    PosAcyclic (tot ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{u} R) ℕ)).obj
      (V ⋙ ChainComplex.single₀ (ModuleCat.{u} R)))) := by
  set B := (alternatingFaceMapComplex (ChainComplex (ModuleCat.{u} R) ℕ)).obj
    (V ⋙ ChainComplex.single₀ (ModuleCat.{u} R)) with hB
  set E := (alternatingFaceMapComplex (ModuleCat.{u} R)).obj V with hE
  let iso := fun m : ℕ => HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (V _⦋m⦌)
  have hzero : ∀ (a b : ℕ) (x : (B.X a).X (b + 1)), x = 0 := fun a b x =>
    @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp))) _ _
  have hdh : ∀ (m : ℕ) (x : (B.X (m + 1)).X 0),
      ((B.d (m + 1) m).f 0).hom x = (iso m).inv.hom ((E.d (m + 1) m).hom ((iso (m + 1)).hom.hom x)) := by
    intro m x
    rw [single₀_d_f_zero]
    rfl
  intro n z hz
  set e := (iso (n + 1)).hom.hom (z ⟨(n + 1, 0), rfl⟩) with he
  have hcyc : ∀ k, (E.d (n + 1) k).hom e = 0 := by
    intro k
    by_cases hk : k = n
    · rw [hk]
      have h1 : ((B.d (n + 1) n).f 0).hom (z ⟨(n + 1, 0), rfl⟩) +
          ((-1 : R) ^ n) • ((B.X n).d (0 + 1) 0).hom (z ⟨(n, 0 + 1), rfl⟩) = 0 :=
        congrFun ((tot_d_apply B (n + 1) n rfl z).symm.trans (hz n)) ⟨(n, 0), rfl⟩
      rw [hzero _ _ (z ⟨(n, 0 + 1), _⟩), map_zero, smul_zero, add_zero, hdh] at h1
      have h2 := congrArg (iso n).hom.hom h1
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, map_zero] at h2
      exact h2
    · rw [E.shape (n + 1) k (fun h => hk (by simp at h; omega))]; rfl
  obtain ⟨c, hc⟩ := hV n e hcyc
  refine ⟨totSingle B (n + 2) (n + 2) 0 ((iso (n + 2)).inv.hom c), ?_⟩
  rw [tot_d_apply B (n + 2) (n + 1) rfl]
  funext p
  obtain ⟨⟨a, b⟩, hp⟩ := p
  cases b with
  | succ b => exact (hzero _ _ _).trans (hzero _ _ _).symm
  | zero =>
    obtain rfl : a = n + 1 := by simpa using hp
    rw [totD_apply]
    simp only
    rw [totSingle_self, totSingle_ne_fst (B := B) (n + 2) (n + 2) 0 _ ⟨(n + 1, 0 + 1), _⟩
      (by simp), map_zero, smul_zero, add_zero, hdh]
    rw [← ModuleCat.comp_apply (iso (n + 2)).inv, Iso.inv_hom_id, ModuleCat.id_apply, hc, he,
      ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

/-- The total complex of `Δ[a] ⊠ Δ[b]` is positively acyclic: each augmented column
`Δ[a]_m × Δ[b] → Δ[a]_m` has an extra degeneracy, so by the column lemma the total complex is
quasi-isomorphic to the row `C_*(Δ[a] × pt)`, which again has an extra degeneracy. -/
theorem posAcyclic_totChains_bisimplex (a b : ℕ) :
    PosAcyclic ((totChains R).obj (bisimplex.{u} a b)) := by
  let F : Type u ⥤ ModuleCat.{u} R := sigmaConst.obj (ModuleCat.of R R)
  let W := colAug.{u} a b ⋙ (SimplicialObject.Augmented.whiskering (Type u) _).obj F
  let εW := Functor.whiskerLeft W (AlternatingFaceMapComplex.ε (C := ModuleCat.{u} R))
  let φ : (bicomplexFunctor R).obj (bisimplex.{u} a b) ⟶
      (alternatingFaceMapComplex (ChainComplex (ModuleCat.{u} R) ℕ)).obj
        ((W ⋙ SimplicialObject.Augmented.point) ⋙ ChainComplex.single₀ (ModuleCat.{u} R)) :=
    (alternatingFaceMapComplex (ChainComplex (ModuleCat.{u} R) ℕ)).map εW
  have hcol : ∀ m, QuasiIso (φ.f m) := fun m =>
    ((colAugExtraDegeneracy.{u} a b (op ⦋m⦌)).map F).homotopyEquiv.quasiIso_hom
  have hrow : PosAcyclic ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
      (W ⋙ SimplicialObject.Augmented.point)) :=
    posAcyclic_of_extraDegeneracy
      (augProd (stdAug.{u} a) (SimplicialObject.Augmented.const.obj (stdAug.{u} b).right))
      (augProdExtraDegeneracy (SSet.Augmented.StandardSimplex.extraDegeneracy ⦋a⦌)
        (ExtraDegeneracy.const _))
  have hq : QuasiIso (totMap φ) := quasiIso_totMap φ hcol
  exact posAcyclic_of_quasiIso (hφ := hq) (totMap φ) (posAcyclic_tot_single₀ _ hrow)

end ModelAcyclicity

section EilenbergZilber

open SSet

variable (R : Type u) [CommRing R]

/-- The index `(0, 0)` of total degree `0`. -/
abbrev anti00 : Anti 0 := ⟨(0, 0), rfl⟩

theorem anti0_eq (p : Anti 0) : p = anti00 := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  obtain rfl : a = 0 := by simp only at h; omega
  obtain rfl : b = 0 := by simp only at h; omega
  rfl

/-- Degree `0` of the total complex projects onto the `(0,0)` component, which is degree `0`
of the chains on the diagonal. -/
noncomputable def ezZero (X : SimplicialObject SSet.{u}) :
    ((totChains R).obj X).X 0 →ₗ[R] ((diagChains R).obj X).X 0 :=
  LinearMap.proj (R := R) (φ := fun p : Anti 0 =>
    ((((bicomplexFunctor R).obj X).X p.1.1).X p.1.2)) anti00

/-- The inverse of `ezZero`. -/
noncomputable def ezZeroInv (X : SimplicialObject SSet.{u}) :
    ((diagChains R).obj X).X 0 →ₗ[R] ((totChains R).obj X).X 0 :=
  LinearMap.single R (fun p : Anti 0 => ((((bicomplexFunctor R).obj X).X p.1.1).X p.1.2)) anti00

theorem ezZero_natural (X Y : SimplicialObject SSet.{u}) (h : X ⟶ Y)
    (x : ((totChains R).obj X).X 0) :
    ezZero R Y ((((totChains R).map h).f 0).hom x) =
      (((diagChains R).map h).f 0).hom (ezZero R X x) := rfl

theorem ezZeroInv_natural (X Y : SimplicialObject SSet.{u}) (h : X ⟶ Y)
    (x : ((diagChains R).obj X).X 0) :
    ezZeroInv R Y ((((diagChains R).map h).f 0).hom x) =
      (((totChains R).map h).f 0).hom (ezZeroInv R X x) := by
  funext p
  rw [anti0_eq p]
  exact (Pi.single_eq_same (M := fun p : Anti 0 => ((((bicomplexFunctor R).obj Y).X p.1.1).X p.1.2))
    anti00 _).trans (congrArg _ (Pi.single_eq_same (M := fun p : Anti 0 =>
      ((((bicomplexFunctor R).obj X).X p.1.1).X p.1.2)) anti00 x)).symm

theorem ezZero_ezZeroInv (X : SimplicialObject SSet.{u}) (x : ((diagChains R).obj X).X 0) :
    ezZero R X (ezZeroInv R X x) = x := by
  exact Pi.single_eq_same (M := fun p : Anti 0 => ((((bicomplexFunctor R).obj X).X p.1.1).X p.1.2))
    anti00 x

theorem ezZeroInv_ezZero (X : SimplicialObject SSet.{u}) (x : ((totChains R).obj X).X 0) :
    ezZeroInv R X (ezZero R X x) = x := by
  funext p
  rw [anti0_eq p]
  exact Pi.single_eq_same (M := fun p : Anti 0 => ((((bicomplexFunctor R).obj X).X p.1.1).X p.1.2))
    anti00 (x anti00)

theorem Δ0_subsingleton (k : ℕ) : Subsingleton ((ΔU.{u} 0).obj (op ⦋k⦌)) :=
  ⟨fun x y => stdSimplex.ext x y fun i => Fin.ext (by have := (x i).2; have := (y i).2; omega)⟩

theorem ezZero_d_one (X : SimplicialObject SSet.{u}) (x : TotX ((bicomplexFunctor R).obj X) 1) :
    ezZero R X ((((totChains R).obj X).d 1 0).hom x) =
      ((((bicomplexFunctor R).obj X).d 1 0).f 0).hom (x ⟨(1, 0), rfl⟩) +
        ((((bicomplexFunctor R).obj X).X 0).d 1 0).hom (x ⟨(0, 1), rfl⟩) := by
  change (((tot ((bicomplexFunctor R).obj X)).d 1 0).hom x) anti00 = _
  rw [tot_d_apply _ 1 0 rfl x, totD_apply, pow_zero, one_smul]

theorem ez_h1 (j : Anti 1) :
    ∃ c : ((diagChains R).obj ((totFree (R := R)).M 1 j)).X 1,
      (((diagChains R).obj _).d 1 0).hom c =
        ezZero R _ ((((totChains R).obj _).d 1 0).hom ((totFree (R := R)).ι 1 j)) := by
  obtain ⟨⟨a, b⟩, hab⟩ := j
  rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by simp only at hab; omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let M := bisimplex.{u} 1 0
    let B := (bicomplexFunctor R).obj M
    let ι : TotX B 1 := Pi.single (M := fun p : Anti 1 => (B.X p.1.1).X p.1.2) ⟨(1, 0), hab⟩
      (uchain R (bisimplexι 1 0))
    let σ : (diagFunctor.obj M) _⦋1⦌ :=
      ((bisimplexι 1 0).1, stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
    refine ⟨uchain R σ, ?_⟩
    have e1 : (((diagChains R).obj M).d 1 0).hom (uchain R σ) =
        ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) • uchain R ((diagFunctor.obj M).δ i σ) :=
      uchain_d _ 0 σ
    have e2 : ezZero R M ((((totChains R).obj M).d 1 0).hom ι) =
        ((B.d 1 0).f 0).hom (ι ⟨(1, 0), rfl⟩) + ((B.X 0).d 1 0).hom (ι ⟨(0, 1), rfl⟩) :=
      ezZero_d_one R M ι
    have e3 : ι ⟨(1, 0), rfl⟩ = uchain R (bisimplexι 1 0) := Pi.single_eq_same _ _
    have e4 : ι ⟨(0, 1), rfl⟩ = 0 := Pi.single_eq_of_ne (by simp) _
    have e5 : ((B.d 1 0).f 0).hom (uchain R (bisimplexι 1 0)) =
        ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) • uchain R ((M.δ i).app (op ⦋0⦌) (bisimplexι 1 0)) :=
      bicomplex_dh_uchain M 0 0 _
    show (((diagChains R).obj M).d 1 0).hom (uchain R σ) =
      ezZero R M ((((totChains R).obj M).d 1 0).hom ι)
    rw [e1, e2, e3, e4, map_zero, add_zero, e5]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    exact Prod.ext rfl (@Subsingleton.elim _ (Δ0_subsingleton 0) _ _)
  · let M := bisimplex.{u} 0 1
    let B := (bicomplexFunctor R).obj M
    let ι : TotX B 1 := Pi.single (M := fun p : Anti 1 => (B.X p.1.1).X p.1.2) ⟨(0, 1), hab⟩
      (uchain R (bisimplexι 0 1))
    let σ : (diagFunctor.obj M) _⦋1⦌ :=
      (stdSimplex.objEquiv.symm (SimplexCategory.σ 0), (bisimplexι 0 1).2)
    refine ⟨uchain R σ, ?_⟩
    have e1 : (((diagChains R).obj M).d 1 0).hom (uchain R σ) =
        ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) • uchain R ((diagFunctor.obj M).δ i σ) :=
      uchain_d _ 0 σ
    have e2 : ezZero R M ((((totChains R).obj M).d 1 0).hom ι) =
        ((B.d 1 0).f 0).hom (ι ⟨(1, 0), rfl⟩) + ((B.X 0).d 1 0).hom (ι ⟨(0, 1), rfl⟩) :=
      ezZero_d_one R M ι
    have e3 : ι ⟨(0, 1), rfl⟩ = uchain R (bisimplexι 0 1) := Pi.single_eq_same _ _
    have e4 : ι ⟨(1, 0), rfl⟩ = 0 := Pi.single_eq_of_ne (by simp) _
    have e5 : ((B.X 0).d 1 0).hom (uchain R (bisimplexι 0 1)) =
        ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) • uchain R ((M.obj (op ⦋0⦌)).δ i (bisimplexι 0 1)) :=
      uchain_d _ 0 _
    show (((diagChains R).obj M).d 1 0).hom (uchain R σ) =
      ezZero R M ((((totChains R).obj M).d 1 0).hom ι)
    have e2' : ezZero R M ((((totChains R).obj M).d 1 0).hom ι) =
        ((B.X 0).d 1 0).hom (ι ⟨(0, 1), rfl⟩) := by
      rw [e2, e4, map_zero, zero_add]
    rw [e1, e2', e3, e5]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    exact Prod.ext (@Subsingleton.elim _ (Δ0_subsingleton 0) _ _) rfl

theorem ez_h1' (j : Unit) :
    ∃ c : ((totChains R).obj ((diagFree (R := R)).M 1 j)).X 1,
      (((totChains R).obj _).d 1 0).hom c =
        ezZeroInv R _ ((((diagChains R).obj _).d 1 0).hom ((diagFree (R := R)).ι 1 j)) := by
  let M := bisimplex.{u} 1 1
  let B := (bicomplexFunctor R).obj M
  let s := (bisimplexι.{u} 1 1).1
  let t := (bisimplexι.{u} 1 1).2
  let α : (M.obj (op ⦋1⦌)).obj (op ⦋0⦌) := (s, (ΔU 1).δ 0 t)
  let β : (M.obj (op ⦋0⦌)).obj (op ⦋1⦌) := ((ΔU 1).δ 1 s, t)
  let fam := fun p : Anti 1 => ((B.X p.1.1).X p.1.2 : Type u)
  let c : TotX B 1 := Pi.single (M := fam) ⟨(1, 0), rfl⟩ (uchain R α) +
    Pi.single (M := fam) ⟨(0, 1), rfl⟩ (uchain R β)
  refine ⟨c, ?_⟩
  let ιC : (diagFunctor.obj M) _⦋1⦌ := bisimplexι 1 1
  show (((totChains R).obj M).d 1 0).hom c =
    ezZeroInv R M ((((diagChains R).obj M).d 1 0).hom (uchain R ιC))
  funext p
  rw [anti0_eq p]
  have c10 : c ⟨(1, 0), rfl⟩ = uchain R α :=
    (congrArg₂ (· + ·) (Pi.single_eq_same (M := fam) _ _)
      (Pi.single_eq_of_ne (M := fam) (by simp) _)).trans (add_zero _)
  have c01 : c ⟨(0, 1), rfl⟩ = uchain R β :=
    (congrArg₂ (· + ·) (Pi.single_eq_of_ne (M := fam) (by simp) _)
      (Pi.single_eq_same (M := fam) _ _)).trans (zero_add _)
  have L : ((((totChains R).obj M).d 1 0).hom c) anti00 =
      ((B.d 1 0).f 0).hom (uchain R α) + ((B.X 0).d 1 0).hom (uchain R β) := by
    have := ezZero_d_one R M c
    rw [c10, c01] at this
    exact this
  have Rr : (ezZeroInv R M ((((diagChains R).obj M).d 1 0).hom (uchain R ιC))) anti00 =
      (((diagChains R).obj M).d 1 0).hom (uchain R ιC) :=
    Pi.single_eq_same (M := fun p : Anti 0 => (B.X p.1.1).X p.1.2) anti00 _
  rw [L, Rr]
  have e1 : (((diagChains R).obj M).d 1 0).hom (uchain R ιC) =
      ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) •
        uchain R (Z := M.obj (op ⦋0⦌)) (((ΔU 1).δ i s, (ΔU 1).δ i t)) :=
    uchain_d _ 0 ιC
  have e2 : ((B.d 1 0).f 0).hom (uchain R α) =
      ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) •
        uchain R (Z := M.obj (op ⦋0⦌)) (((ΔU 1).δ i s, (ΔU 1).δ 0 t)) :=
    bicomplex_dh_uchain M 0 0 α
  have e3 : ((B.X 0).d 1 0).hom (uchain R β) =
      ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) •
        uchain R (Z := M.obj (op ⦋0⦌)) (((ΔU 1).δ 1 s, (ΔU 1).δ i t)) :=
    uchain_d _ 0 β
  rw [e1, e2, e3]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul]
  abel

/-- The Eilenberg–Zilber (shuffle-type) natural chain map `Tot(R[X]) ⟶ C_*(diag X; R)`,
constructed by acyclic models; it is the identity in degree `0`. -/
noncomputable def ezHom : totChains R ⟶ diagChains R :=
  (totFree (R := R)).natTrans (ezZero R) (ezZero_natural R) (ez_h1 R)
    (fun n _ z hz => posAcyclic_diagChains_bisimplex _ _ n z hz)

/-- The Alexander–Whitney-type natural chain map `C_*(diag X; R) ⟶ Tot(R[X])`, constructed by
acyclic models; it is the identity in degree `0`. -/
noncomputable def ezInv : diagChains R ⟶ totChains R :=
  (diagFree (R := R)).natTrans (ezZeroInv R) (ezZeroInv_natural R) (ez_h1' R)
    (fun n _ z hz => posAcyclic_totChains_bisimplex _ _ n z hz)

theorem ezHom_app_f_zero (X : SimplicialObject SSet.{u}) (x : ((totChains R).obj X).X 0) :
    (((ezHom R).app X).f 0).hom x = ezZero R X x :=
  (totFree (R := R)).natTrans_app_f_zero (ezZero R) (ezZero_natural R) (ez_h1 R)
    _ X x

theorem ezInv_app_f_zero (X : SimplicialObject SSet.{u}) (x : ((diagChains R).obj X).X 0) :
    (((ezInv R).app X).f 0).hom x = ezZeroInv R X x :=
  (diagFree (R := R)).natTrans_app_f_zero (ezZeroInv R) (ezZeroInv_natural R)
    (ez_h1' R) _ X x

/-- **Generalized Eilenberg–Zilber theorem** (Dold–Puppe), for bisimplicial sets: the total
complex of the bicomplex `R[X_{•,•}]` and the chains on the diagonal are naturally chain
homotopy equivalent, via `ezHom`/`ezInv`. -/
noncomputable def eilenbergZilber (X : SimplicialObject SSet.{u}) :
    HomotopyEquiv ((totChains R).obj X) ((diagChains R).obj X) where
  hom := (ezHom R).app X
  inv := (ezInv R).app X
  homotopyHomInvId :=
    (totFree (R := R)).homotopy (ezHom R ≫ ezInv R) (𝟙 _)
      (fun Y x => by
        change (((ezInv R).app Y).f 0).hom ((((ezHom R).app Y).f 0).hom x) = x
        rw [ezHom_app_f_zero, ezInv_app_f_zero, ezZeroInv_ezZero])
      (fun n _ z hz => posAcyclic_totChains_bisimplex _ _ n z hz) X
  homotopyInvHomId :=
    (diagFree (R := R)).homotopy (ezInv R ≫ ezHom R) (𝟙 _)
      (fun Y x => by
        change (((ezHom R).app Y).f 0).hom ((((ezInv R).app Y).f 0).hom x) = x
        rw [ezInv_app_f_zero, ezHom_app_f_zero, ezZero_ezZeroInv])
      (fun n _ z hz => posAcyclic_diagChains_bisimplex _ _ n z hz) X

instance (X : SimplicialObject SSet.{u}) : QuasiIso ((ezHom R).app X) :=
  (eilenbergZilber R X).quasiIso_hom

end EilenbergZilber

section Comparison

open SSet

variable {R : Type u} [CommRing R]

/-- The total complex functor sends columnwise quasi-isomorphisms to quasi-isomorphisms. -/
theorem quasiIso_totChains_map {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ a : ℕ, QuasiIso (chainComplexMap (f.app (op ⦋a⦌)) (ModuleCat.of R R))) :
    QuasiIso ((totChains R).map f) :=
  quasiIso_totMap ((bicomplexFunctor R).map f) hf

/-- **Bisimplicial homology comparison.** Let `f : X ⟶ Y` be a map of bisimplicial sets and
`R` a commutative ring. If for every outer degree `a` the map of inner simplicial sets
`X_{a,•} ⟶ Y_{a,•}` induces a quasi-isomorphism on unnormalized `R`-chains, then so does
`diag f`. No Kan condition is needed. -/
theorem quasiIso_diag_of_columnwise {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ a : ℕ, QuasiIso (chainComplexMap (f.app (op ⦋a⦌)) (ModuleCat.of R R))) :
    QuasiIso (chainComplexMap (diagFunctor.map f) (ModuleCat.of R R)) := by
  have h1 : QuasiIso ((totChains R).map f) := quasiIso_totChains_map f hf
  have h2 : QuasiIso ((totChains R).map f ≫ (ezHom R).app Y) := inferInstance
  rw [(ezHom R).naturality f] at h2
  exact (quasiIso_iff_comp_left ((ezHom R).app X)
    ((diagChains R).map f)).1 h2

/-- The homology form of `quasiIso_diag_of_columnwise`. -/
theorem isIso_homologyMap_diag_of_columnwise {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ (a n : ℕ), IsIso (SSet.homologyMap (f.app (op ⦋a⦌)) (ModuleCat.of R R) n))
    (n : ℕ) : IsIso (SSet.homologyMap (diagFunctor.map f) (ModuleCat.of R R) n) := by
  have hq : QuasiIso (chainComplexMap (diagFunctor.map f) (ModuleCat.of R R)) :=
    quasiIso_diag_of_columnwise f fun a =>
      (quasiIso_iff _).2 fun m => (quasiIsoAt_iff_isIso_homologyMap _ m).2 (hf a m)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n)

end Comparison

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
