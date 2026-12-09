module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.AugmentedRealization
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct

@[expose] public section

/-!
# The realization of an augmented simplicial space with an extra degeneracy is contractible onto the
base

Let `X : SimplicialObject.Augmented TopCat` have an extra degeneracy `ed` (Mathlib
`SimplicialObject.Augmented.ExtraDegeneracy`, with all its equations). Write `Y = X.left`,
`T = X.right` and `ε = X.hom`.

* `shift α : ⦋m+1⦌ ⟶ ⦋n+1⦌` (`0 ↦ 0`, `i+1 ↦ α(i)+1`), with `shift_δ`, `shift_σ`, `shift_comp`,
  `shift_id`;
* `s_map`: **shift naturality** of the extra degeneracy for every ordinal map `α`,
  `s (Y(α) z) = Y(shift α) (s z)`. It is proved from the face and degeneracy equations of `ed` by
  induction through the factorizations `eq_comp_δ_of_not_surjective` /
  `eq_σ_comp_of_not_injective`.
* `cone l t = (1 - λ, λ t)`: the cone coordinates, compatible with the shift (`cone_simplexMap`),
  equal to the face `δ⁰` at `λ = 1` (`cone_one`) and to the vertex `0` at `λ = 0` (`cone_zero`).
* `Hfun : Q Y × I → Q Y`, `([z, t], λ) ↦ [s z, cone λ t]`. It is well defined by `s_map` and
  `cone_simplexMap`, and continuous by `StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id` (`I` is locally
  compact, so `quotMk × id` is a quotient map).
* `sec : T → Q Y`, `τ ↦ [s' τ, *]`, a section of `augQ` (`augQ_sec`, from `s'_comp_ε`).
* `Hfun_zero`: `Hfun (x, 0) = sec (augQ x)` (from `s₀_comp_δ₁` and the shift naturality at the
  vertex). `Hfun_one`: `Hfun (x, 1) = x` (from `s_comp_δ₀`).
* **`homotopyEquiv`**: `augQ : Q Y → T` is a homotopy equivalence with inverse `sec`.
  **`isWeak_augQ_of_extraDegeneracy`**: hence it is a weak homotopy equivalence.

The homotopy is relative to nothing and needs no separation or properness hypothesis on `Y`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

namespace ExtraContraction

/-- **The shift of an ordinal map**: `0 ↦ 0`, `i + 1 ↦ α(i) + 1`. -/
def shift {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun j => Fin.cases 0 (fun i => (α.toOrderHom i).succ) j
      monotone' := by
        intro a b hab
        induction a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (by simp)
          | succ b =>
            simp only [Fin.cases_succ, Fin.succ_le_succ_iff]
            exact α.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab) }

@[simp] lemma shift_zero {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : (shift α).toOrderHom 0 = 0 := rfl

@[simp] lemma shift_succ {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (shift α).toOrderHom i.succ = (α.toOrderHom i).succ := rfl

lemma shift_ext {m n : ℕ} {f g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌} (h0 : f.toOrderHom 0 = g.toOrderHom 0)
    (hs : ∀ i : Fin (m + 1), f.toOrderHom i.succ = g.toOrderHom i.succ) : f = g := by
  ext j : 3
  induction j using Fin.cases with
  | zero => exact h0
  | succ i => exact hs i

lemma shift_id (n : ℕ) : shift (𝟙 ⦋n⦌) = 𝟙 _ := shift_ext rfl (fun _ => rfl)

lemma shift_comp {l m n : ℕ} (α : ⦋l⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) :
    shift (α ≫ β) = shift α ≫ shift β := shift_ext rfl (fun _ => rfl)

lemma shift_δ {n : ℕ} (i : Fin (n + 2)) : shift (δ i) = δ i.succ := by
  refine shift_ext ?_ (fun k => ?_)
  · change (0 : Fin (n + 3)) = i.succ.succAbove 0
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
    rfl
  · change (i.succAbove k).succ = i.succ.succAbove k.succ
    exact (Fin.succ_succAbove_succ i k).symm

lemma shift_σ {n : ℕ} (i : Fin (n + 1)) : shift (σ i) = σ i.succ := by
  refine shift_ext ?_ (fun k => ?_)
  · change (0 : Fin (n + 2)) = i.succ.predAbove 0
    rw [Fin.predAbove_of_le_castSucc _ _ (by simp)]
    rfl
  · change (i.predAbove k).succ = i.succ.predAbove k.succ
    exact (Fin.succ_predAbove_succ i k).symm

variable {X : SimplicialObject.Augmented TopCat.{u}} (ed : SimplicialObject.Augmented.ExtraDegeneracy X)

/-- The extra degeneracy, as a function. -/
abbrev sF (n : ℕ) (z : X.left.obj (op ⦋n⦌)) : X.left.obj (op ⦋n + 1⦌) := ed.s n z

lemma s_δ {n : ℕ} (i : Fin (n + 2)) (z : X.left.obj (op ⦋n + 1⦌)) :
    sF ed n (X.left.map (δ i).op z) = X.left.map (shift (δ i)).op (sF ed (n + 1) z) := by
  rw [shift_δ]
  have := congrArg (fun g => g z) (congrArg TopCat.Hom.hom (ed.s_comp_δ n i))
  exact this.symm

lemma s_σ {n : ℕ} (i : Fin (n + 1)) (z : X.left.obj (op ⦋n⦌)) :
    sF ed (n + 1) (X.left.map (σ i).op z) = X.left.map (shift (σ i)).op (sF ed n z) := by
  rw [shift_σ]
  have := congrArg (fun g => g z) (congrArg TopCat.Hom.hom (ed.s_comp_σ n i))
  exact this.symm

/-- **Shift naturality of the extra degeneracy**, for every ordinal map. -/
theorem s_map : ∀ (k : ℕ) {m n : ℕ} (_ : m + n ≤ k) (α : ⦋m⦌ ⟶ ⦋n⦌) (z : X.left.obj (op ⦋n⦌)),
    sF ed m (X.left.map α.op z) = X.left.map (shift α).op (sF ed n z) := by
  intro k
  induction k with
  | zero =>
    intro m n h α z
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    have : α = 𝟙 _ := Subsingleton.elim _ _
    subst this
    rw [shift_id]
    simp
  | succ k ih =>
    intro m n h α z
    by_cases hs : Function.Surjective α.toOrderHom
    · by_cases hi : Function.Injective α.toOrderHom
      · have hmn : m = n := by
          have := Fintype.card_of_bijective ⟨hi, hs⟩
          simpa using this
        subst hmn
        have : IsIso α := isIso_of_bijective ⟨hi, hs⟩
        rw [eq_id_of_isIso α, shift_id]
        simp
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
          rcases m with _ | m'
          · exact absurd (fun a b _ => Subsingleton.elim (α := Fin 1) a b) hi
          · exact ⟨m', rfl⟩
        obtain ⟨i, α', rfl⟩ := eq_σ_comp_of_not_injective α hi
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, s_σ, shift_comp, op_comp,
          Functor.map_comp, ConcreteCategory.comp_apply, ih (by omega) α' z]
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        rcases n with _ | n'
        · exact absurd (fun b => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hs
        · exact ⟨n', rfl⟩
      obtain ⟨i, α', rfl⟩ := eq_comp_δ_of_not_surjective α hs
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ih (by omega) α', shift_comp,
        op_comp, Functor.map_comp, ConcreteCategory.comp_apply, s_δ]

/-! ### The cone coordinates -/

open StableAdams.SimplicialSpaceRealization

open scoped unitInterval

/-- The cone function `(1 - λ, λ t₀, …, λ tₘ)`. -/
def coneFun {m : ℕ} (l : I) (t : Δ.{u} ⦋m⦌) : Fin (m + 2) → ℝ :=
  fun j => Fin.cases (1 - (l : ℝ)) (fun i => (l : ℝ) * coord t i) j

lemma coord_nonneg {n : SimplexCategory} (t : Δ.{u} n) (j : Fin (n.len + 1)) : 0 ≤ coord t j :=
  t.down.nonneg j

lemma sum_coord {n : SimplexCategory} (t : Δ.{u} n) : ∑ j, coord t j = 1 :=
  t.down.total_of_fintype

lemma coneFun_mem {m : ℕ} (l : I) (t : Δ.{u} ⦋m⦌) : coneFun l t ∈ stdSimplex ℝ (Fin (m + 2)) := by
  refine ⟨fun j => ?_, ?_⟩
  · induction j using Fin.cases with
    | zero => exact sub_nonneg.2 l.2.2
    | succ i => exact mul_nonneg l.2.1 (coord_nonneg t i)
  · rw [Fin.sum_univ_succ]
    simp only [coneFun, Fin.cases_zero, Fin.cases_succ]
    rw [← Finset.mul_sum]
    have := sum_coord t
    simp only [SimplexCategory.len_mk] at this
    rw [this]
    ring

/-- **The cone point** `(1 - λ, λ t)` in the `(m+1)`-simplex. -/
def cone {m : ℕ} (l : I) (t : Δ.{u} ⦋m⦌) : Δ.{u} ⦋m + 1⦌ :=
  ⟨⟨Finsupp.equivFunOnFinite.symm (coneFun l t), fun j => (coneFun_mem l t).1 j, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (coneFun_mem l t).2⟩⟩

lemma coord_cone {m : ℕ} (l : I) (t : Δ.{u} ⦋m⦌) (j : Fin (m + 2)) :
    coord (cone l t) j = coneFun l t j := rfl

lemma Δ_ext {n : SimplexCategory} {t t' : Δ.{u} n} (h : ∀ j, coord t j = coord t' j) : t = t' := by
  apply ULift.ext
  apply Convexity.StdSimplex.ext
  ext j
  exact h j

lemma continuous_coneFun (m : ℕ) (j : Fin (m + 2)) :
    Continuous fun p : Δ.{u} ⦋m⦌ × I => coneFun p.2 p.1 j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  · exact (continuous_subtype_val.comp continuous_snd).mul ((continuous_coord i).comp continuous_fst)

lemma continuous_cone (m : ℕ) : Continuous fun p : Δ.{u} ⦋m⦌ × I => cone p.2 p.1 := by
  have h : Continuous fun p : Δ.{u} ⦋m⦌ × I => (cone p.2 p.1).down :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous_iff.2
      (continuous_pi fun j => continuous_coneFun m j)
  exact continuous_uliftUp.comp h

@[simp] lemma shift_hom_zero {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    ConcreteCategory.hom (shift α) 0 = 0 := rfl

@[simp] lemma shift_hom_succ {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    ConcreteCategory.hom (shift α) i.succ = (ConcreteCategory.hom α i).succ := rfl

@[simp] lemma coneFun_zero {m : ℕ} (l : I) (t : Δ.{u} ⦋m⦌) : coneFun l t 0 = 1 - (l : ℝ) := rfl

@[simp] lemma coneFun_succ {m : ℕ} (l : I) (t : Δ.{u} ⦋m⦌) (i : Fin (m + 1)) :
    coneFun l t i.succ = (l : ℝ) * coord t i := rfl

/-- **The cone is compatible with the shift.** -/
lemma cone_simplexMap {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (l : I) (t : Δ.{u} ⦋m⦌) :
    simplexMap (shift α) (cone l t) = cone l (simplexMap α t) := by
  classical
  refine Δ_ext fun j => ?_
  rw [coord_simplexMap, coord_cone, Finset.sum_filter, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [coord_cone]
  · simp [coord_cone, coord_simplexMap, Finset.sum_filter, Finset.mul_sum, eq_comm (a := (0 : Fin _)),
      Fin.succ_ne_zero]

@[simp] lemma δ0_hom {m : ℕ} (i : Fin (m + 1)) :
    ConcreteCategory.hom (δ (0 : Fin (m + 2))) i = i.succ := congrFun Fin.succAbove_zero i

/-- At `λ = 1` the cone point is the face `δ⁰`. -/
lemma cone_one {m : ℕ} (t : Δ.{u} ⦋m⦌) : cone 1 t = simplexMap (δ (0 : Fin (m + 2))) t := by
  classical
  refine Δ_ext fun j => ?_
  rw [coord_simplexMap, coord_cone, Finset.sum_filter]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [coneFun_zero, Set.Icc.coe_one, sub_self, δ0_hom]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    simp [Fin.succ_ne_zero]
  · simp only [coneFun_succ, Set.Icc.coe_one, one_mul, δ0_hom, Fin.succ_inj]
    rw [Finset.sum_ite_eq']
    simp

/-- The vertex `0 : ⦋0⦌ ⟶ ⦋m+1⦌`. -/
def v0 (m : ℕ) : ⦋0⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.const _ _ 0

@[simp] lemma v0_hom (m : ℕ) (i : Fin 1) : ConcreteCategory.hom (v0 m) i = 0 := rfl

/-- At `λ = 0` the cone point is the vertex `0`. -/
lemma cone_zero {m : ℕ} (t : Δ.{u} ⦋m⦌) : cone 0 t = simplexMap (v0 m) default := by
  classical
  refine Δ_ext fun j => ?_
  rw [coord_simplexMap, coord_cone, Finset.sum_filter]
  have h1 : coord (default : Δ.{u} ⦋0⦌) 0 = 1 := by
    have := sum_coord (default : Δ.{u} ⦋0⦌)
    simpa using this
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [coneFun_zero, Set.Icc.coe_zero, sub_zero, v0_hom, ↓reduceIte]
    exact (sum_coord _).symm
  · simp [eq_comm (a := (0 : Fin _)), Fin.succ_ne_zero]

/-! ### The contraction of the realization -/

variable (X) in
/-- The augmentation as a map to the constant simplicial space. -/
abbrev εc : X.left ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X.right := X.hom

/-- The value of the contracting homotopy on a generator. -/
def Hgen (g : Gen X.left) (l : I) : Q X.left :=
  mk ⦋g.1.len + 1⦌ (sF ed g.1.len g.2.1) (cone l g.2.2)

lemma Hgen_rel {a b : Gen X.left} (h : Rel X.left a b) (l : I) : Hgen ed a l = Hgen ed b l := by
  cases h with
  | mk α z t =>
    change mk ⦋_⦌ (sF ed _ (X.left.map α.op z)) (cone l t) = mk ⦋_⦌ (sF ed _ z) (cone l (simplexMap α t))
    rw [s_map ed _ le_rfl α z, mk_rel, cone_simplexMap]

/-- **The contracting homotopy** `Q Y × I → Q Y`. -/
def Hfun (p : Q X.left × I) : Q X.left :=
  Quot.lift (fun g => Hgen ed g p.2) (fun _ _ h => Hgen_rel ed h p.2) p.1

lemma continuous_Hfun : Continuous (Hfun ed) := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id (isQuotientMap_quotMk (Z := X.left)) _ ?_
  change Continuous fun p : Gen X.left × I => Hgen ed p.1 p.2
  have h : Continuous fun q : (Σ n : SimplexCategory, (X.left.obj (op n) × Δ.{u} n) × I) =>
      Hgen ed ⟨q.1, q.2.1⟩ q.2.2 := by
    refine continuous_sigma fun n => ?_
    change Continuous fun q : (X.left.obj (op n) × Δ.{u} n) × I =>
      mk ⦋n.len + 1⦌ (sF ed n.len q.1.1) (cone q.2 q.1.2)
    refine (continuous_mk ⦋n.len + 1⦌).comp
      (((ed.s n.len).hom.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_cone n.len).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  let e : Gen X.left × I ≃ₜ Σ n : SimplexCategory, (X.left.obj (op n) × Δ.{u} n) × I :=
    Homeomorph.sigmaProdDistrib
  have := h.comp e.continuous
  convert this using 1
  funext ⟨⟨n, z, t⟩, l⟩
  rfl

/-- **The section** `T → Q Y`, `τ ↦ [s'(τ), *]`. -/
def sec : C(X.right, Q X.left) :=
  (⟨fun p => mk ⦋0⦌ p.1 p.2, continuous_mk ⦋0⦌⟩ : C(X.left.obj (op ⦋0⦌) × Δ.{u} ⦋0⦌, Q X.left)).comp
    ((ed.s'.hom).prodMk (ContinuousMap.const _ default))

lemma augQ_sec (τ : X.right) : AugRealization.augQ (εc X) (sec ed τ) = τ :=
  congrArg (fun g => g τ) (congrArg TopCat.Hom.hom ed.s'_comp_ε)

lemma v0_eq (n : ℕ) : v0 n = δ (1 : Fin 2) ≫ shift (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) := by
  ext i : 3
  have : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst this
  rfl

lemma vertex_s (n : ℕ) (z : X.left.obj (op ⦋n⦌)) :
    X.left.map (v0 n).op (sF ed n z) = ed.s' (X.hom.app (op ⦋n⦌) z) := by
  rw [v0_eq, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    ← s_map ed _ le_rfl (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) z]
  have h1 := congrArg (fun g => g (X.left.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z))
    (congrArg TopCat.Hom.hom ed.s₀_comp_δ₁)
  refine h1.trans ?_
  change ed.s' (X.hom.app (op ⦋0⦌) (X.left.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z)) = _
  rw [AugRealization.ε_map (εc X)]

lemma Hfun_zero (x : Q X.left) : Hfun ed (x, 0) = sec ed (AugRealization.augQ (εc X) x) := by
  obtain ⟨n, z, t, rfl⟩ := mk_surjective x
  change mk ⦋n.len + 1⦌ (sF ed n.len z) (cone 0 t) = mk ⦋0⦌ (ed.s' (X.hom.app (op n) z)) default
  rw [cone_zero, ← mk_rel, vertex_s]

lemma Hfun_one (x : Q X.left) : Hfun ed (x, 1) = x := by
  obtain ⟨n, z, t, rfl⟩ := mk_surjective x
  change mk ⦋n.len + 1⦌ (sF ed n.len z) (cone 1 t) = mk n z t
  rw [cone_one, ← mk_rel]
  congr 1
  exact congrArg (fun g => g z) (congrArg TopCat.Hom.hom (ed.s_comp_δ₀ n.len))

/-- **The contracting homotopy** from `sec ∘ augQ` to the identity. -/
def contraction : ContinuousMap.Homotopy ((sec ed).comp (AugRealization.augQ (εc X)))
    (ContinuousMap.id (Q X.left)) where
  toFun p := Hfun ed (p.2, p.1)
  continuous_toFun := (continuous_Hfun ed).comp (continuous_snd.prodMk continuous_fst)
  map_zero_left x := Hfun_zero ed x
  map_one_left x := Hfun_one ed x

/-- **The realization of an augmented simplicial space with an extra degeneracy is homotopy
equivalent to its base**, through the realized augmentation. -/
def homotopyEquiv : ContinuousMap.HomotopyEquiv (Q X.left) X.right where
  toFun := AugRealization.augQ (εc X)
  invFun := sec ed
  left_inv := ⟨contraction ed⟩
  right_inv := by
    have : (AugRealization.augQ (εc X)).comp (sec ed) = ContinuousMap.id _ := by
      ext τ
      exact augQ_sec ed τ
    rw [this]

lemma homotopyEquiv_toFun : (homotopyEquiv ed).toFun = AugRealization.augQ (εc X) := rfl

include ed in
/-- **The realized augmentation is a weak homotopy equivalence.** -/
theorem isWeak_augQ_of_extraDegeneracy :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (AugRealization.augQ (εc X)) :=
  isWeak_of_homotopyEquiv (homotopyEquiv ed)

end ExtraContraction

end StableAdams.EtaleHomotopyType
