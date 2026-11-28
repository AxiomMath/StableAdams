module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.SimplexBoundary
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.GeneratorReduction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal forms of coend generators

For a simplicial space `Z`, every generator `(z, t) ∈ Zₙ × Δⁿ` of the ordinary coend has a unique
**normal form** `(w, v)`: `w ∈ Z_m` nondegenerate (in the underlying simplicial set) and `v ∈ Δ^m`
interior, reached by the face onto the support of `t` followed by the Eilenberg–Zilber degeneracy
(`IsNF`). Normal forms are unique (`isNF_unique`), invariant under the coend relations
(`nf_rel`), have degree at most that of the generator (`nf_le`), and represent the same class in `Q`
and in every truncation `QT N` (`mk_nf`, `mkT_of_isNF`). Consequently:

* `mk_eq_iff_nf`: two generators have the same class in `Q` iff their normal forms agree;
* `truncToQ_injective`: the truncation `Q_N → Q` is injective;
* `nf_lt_of_degen`, `nf_lt_of_bdry`: generators of degree `n` in `P_n = Lₙ × Δⁿ ∪ Zₙ × ∂Δⁿ` have
  normal forms of degree `< n`.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-! ### Simplex points -/

/-- Interior points: all barycentric coordinates positive. -/
def Interior {n : SimplexCategory} (t : Δ.{u} n) : Prop := ∀ i, 0 < coord t i

theorem simplexMap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (t : Δ.{u} a) :
    simplexMap (f ≫ g) t = simplexMap g (simplexMap f t) := by
  change (SimplexCategory.toTop.map (f ≫ g)) t = _
  rw [CategoryTheory.Functor.map_comp]
  rfl

theorem simplexMap_id {a : SimplexCategory} (t : Δ.{u} a) : simplexMap (𝟙 a) t = t := by
  change (SimplexCategory.toTop.map (𝟙 a)) t = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem interior_epi {p q : SimplexCategory} (e : p ⟶ q) [Epi e] {v : Δ.{u} p} (hv : Interior v) :
    Interior (simplexMap e v) := by
  intro j
  rw [coord_simplexMap]
  obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective (f := e)).1 inferInstance j
  exact Finset.sum_pos (fun k _ => hv k) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩

theorem coord_mono_apply {p n : SimplexCategory} (μ : p ⟶ n) [Mono μ] (v : Δ.{u} p)
    (i : Fin (p.len + 1)) : coord (simplexMap μ v) (μ i) = coord v i := by
  rw [coord_simplexMap]
  have hinj := SimplexCategory.mono_iff_injective.1 (inferInstance : Mono μ)
  exact Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun k hk hki =>
    absurd (hinj (Finset.mem_filter.1 hk).2) hki

theorem coord_mono_notMem {p n : SimplexCategory} (μ : p ⟶ n) (v : Δ.{u} p)
    {j : Fin (n.len + 1)} (hj : j ∉ Set.range μ) : coord (simplexMap μ v) j = 0 := by
  rw [coord_simplexMap, Finset.sum_eq_zero]
  intro k hk
  exact absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ hj

/-- **Uniqueness of the support face.** -/
theorem face_unique {p p' n : SimplexCategory} (μ : p ⟶ n) [Mono μ] (μ' : p' ⟶ n) [Mono μ']
    {v : Δ.{u} p} {v' : Δ.{u} p'} (hv : Interior v) (hv' : Interior v')
    (h : simplexMap μ v = simplexMap μ' v') :
    (⟨p, μ, v⟩ : Σ p : SimplexCategory, (p ⟶ n) × Δ.{u} p) = ⟨p', μ', v'⟩ := by
  have hmem : ∀ {q : SimplexCategory} (ν : q ⟶ n) [Mono ν] {w : Δ.{u} q}, Interior w →
      ∀ j, j ∈ Set.range ν ↔ 0 < coord (simplexMap ν w) j := by
    intro q ν _ w hw j
    constructor
    · rintro ⟨i, rfl⟩; rw [coord_mono_apply]; exact hw i
    · intro hj; by_contra hn; rw [coord_mono_notMem ν w hn] at hj; exact lt_irrefl _ hj
  have hrange : Set.range μ = Set.range μ' := by
    ext j; rw [hmem μ hv, hmem μ' hv', h]
  have hinj := SimplexCategory.mono_iff_injective.1 (inferInstance : Mono μ)
  have hinj' := SimplexCategory.mono_iff_injective.1 (inferInstance : Mono μ')
  have hcard : p.len + 1 = p'.len + 1 := by
    have h1 : Fintype.card (Set.range μ.toOrderHom) = p.len + 1 := by
      rw [Set.card_range_of_injective hinj]; simp
    have h2 : Fintype.card (Set.range μ'.toOrderHom) = p'.len + 1 := by
      rw [Set.card_range_of_injective hinj']; simp
    rw [← h1, ← h2]
    have hr : Set.range μ.toOrderHom = Set.range μ'.toOrderHom := hrange
    simp_rw [hr]
  obtain rfl : p = p' := SimplexCategory.ext (by omega)
  have hsm : StrictMono μ := μ.toOrderHom.monotone.strictMono_of_injective hinj
  have hsm' : StrictMono μ' := μ'.toOrderHom.monotone.strictMono_of_injective hinj'
  have hμ : μ = μ' := by
    have := Set.range_injOn_strictMono_of_wellFoundedLT hsm hsm' hrange
    ext i : 3
    exact congrFun this i
  subst hμ
  have hvv : v = v' := Δ_ext fun i => by rw [← coord_mono_apply μ v i, h, coord_mono_apply]
  rw [hvv]

/-- **Existence of the support face.** -/
theorem exists_mono_face {n : SimplexCategory} (t : Δ.{u} n) :
    ∃ (p : SimplexCategory) (μ : p ⟶ n) (_ : Mono μ) (v : Δ.{u} p),
      Interior v ∧ simplexMap μ v = t := by
  obtain ⟨s', δ, t', hδ, hpos⟩ := exists_face n t
  refine ⟨image δ, image.ι δ, inferInstance, simplexMap (factorThruImage δ) t',
    interior_epi _ hpos, ?_⟩
  rw [← simplexMap_comp, image.fac, hδ]

/-! ### Normal forms -/

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

/-- `(w, v) ∈ Z_m × Δ^m` is the normal form of `(z, t) ∈ Zₙ × Δⁿ`. -/
def IsNF {n : SimplexCategory} (z : Z.obj (op n)) (t : Δ.{u} n) {m : ℕ}
    (w : Z.obj (op (SimplexCategory.mk m))) (v : Δ.{u} (SimplexCategory.mk m)) : Prop :=
  w ∈ (uZ Z).nonDegenerate m ∧ ∃ (p : SimplexCategory) (μ : p ⟶ n) (_ : Mono μ) (v' : Δ.{u} p)
    (γ : p ⟶ SimplexCategory.mk m) (_ : Epi γ), Interior v' ∧ simplexMap μ v' = t ∧
      Z.map μ.op z = Z.map γ.op w ∧ simplexMap γ v' = v

theorem exists_isNF {n : SimplexCategory} (z : Z.obj (op n)) (t : Δ.{u} n) :
    ∃ (m : ℕ) (w : Z.obj (op (SimplexCategory.mk m))) (v : Δ.{u} (SimplexCategory.mk m)),
      IsNF z t w v := by
  obtain ⟨p, μ, hμ, v', hv', ht⟩ := exists_mono_face t
  obtain ⟨m, γ, hγ, w, hw⟩ := (uZ Z).exists_nonDegenerate (Z.map μ.op z)
  exact ⟨m, w.1, simplexMap γ v', w.2, p, μ, hμ, v', γ, hγ, hv', ht, hw, rfl⟩

/-- **Uniqueness of normal forms.** -/
theorem isNF_unique {n : SimplexCategory} {z : Z.obj (op n)} {t : Δ.{u} n} {m m' : ℕ}
    {w : Z.obj (op (SimplexCategory.mk m))} {v : Δ.{u} (SimplexCategory.mk m)}
    {w' : Z.obj (op (SimplexCategory.mk m'))} {v' : Δ.{u} (SimplexCategory.mk m')}
    (h : IsNF z t w v) (h' : IsNF z t w' v') :
    (⟨m, w, v⟩ : Σ m : ℕ, Z.obj (op (SimplexCategory.mk m)) × Δ.{u} (SimplexCategory.mk m)) =
      ⟨m', w', v'⟩ := by
  obtain ⟨hw, p, μ, hμ, a, γ, hγ, ha, hta, hz, rfl⟩ := h
  obtain ⟨hw', p', μ', hμ', a', γ', hγ', ha', hta', hz', rfl⟩ := h'
  have hs := face_unique μ μ' ha ha' (hta.trans hta'.symm)
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h2)
  have hzz : Z.map γ.op w = Z.map γ'.op w' := hz.symm.trans hz'
  have hm : m = m' := (uZ Z).unique_nonDegenerate_dim (Z.map γ.op w) γ ⟨w, hw⟩ rfl γ' ⟨w', hw'⟩ hzz
  subst hm
  have hww : (⟨w, hw⟩ : (uZ Z).nonDegenerate m) = ⟨w', hw'⟩ :=
    (uZ Z).unique_nonDegenerate_simplex (Z.map γ.op w) γ ⟨w, hw⟩ rfl γ' ⟨w', hw'⟩ hzz
  have hgg : γ = γ' :=
    (uZ Z).unique_nonDegenerate_map (Z.map γ.op w) γ ⟨w, hw⟩ rfl γ' ⟨w', hw'⟩ hzz
  obtain rfl : w = w' := congrArg Subtype.val hww
  subst hgg
  rfl

/-- **Normal forms are invariant under the coend relation.** -/
theorem isNF_rel {m' n : SimplexCategory} (α : m' ⟶ n) (z : Z.obj (op n)) (t : Δ.{u} m') {k : ℕ}
    {w : Z.obj (op (SimplexCategory.mk k))} {v : Δ.{u} (SimplexCategory.mk k)}
    (h : IsNF (Z.map α.op z) t w v) : IsNF z (simplexMap α t) w v := by
  obtain ⟨hw, p, μ, hμ, a, γ, hγ, ha, rfl, hz, rfl⟩ := h
  set δ := μ ≫ α
  obtain ⟨k2, γ2, hγ2, w2, hw2⟩ := (uZ Z).exists_nonDegenerate (Z.map (image.ι δ).op z)
  change Z.map (image.ι δ).op z = Z.map γ2.op w2.1 at hw2
  have hzδ : Z.map δ.op z = Z.map γ.op w := by
    rw [show δ.op = α.op ≫ μ.op from rfl, Z.map_comp]
    exact hz
  have hzδ' : Z.map δ.op z = Z.map (factorThruImage δ ≫ γ2).op w2.1 := by
    conv_lhs => rw [← image.fac δ]
    rw [op_comp, Z.map_comp, op_comp, Z.map_comp]
    change Z.map (factorThruImage δ).op (Z.map (image.ι δ).op z) = _
    rw [hw2]
    rfl
  have hzz := hzδ.symm.trans hzδ'
  have hk : k = k2 :=
    (uZ Z).unique_nonDegenerate_dim (Z.map γ.op w) γ ⟨w, hw⟩ rfl _ w2 hzz
  subst hk
  have hww : (⟨w, hw⟩ : (uZ Z).nonDegenerate k) = w2 :=
    (uZ Z).unique_nonDegenerate_simplex (Z.map γ.op w) γ ⟨w, hw⟩ rfl _ w2 hzz
  have hgg : γ = factorThruImage δ ≫ γ2 :=
    (uZ Z).unique_nonDegenerate_map (Z.map γ.op w) γ ⟨w, hw⟩ rfl _ w2 hzz
  subst hww
  refine ⟨hw, image δ, image.ι δ, inferInstance, simplexMap (factorThruImage δ) a, γ2, hγ2,
    interior_epi _ ha, ?_, hw2, ?_⟩
  · rw [← simplexMap_comp, image.fac, simplexMap_comp]
  · rw [← simplexMap_comp, ← hgg]

/-- The normal form of a generator. -/
def nf (g : Gen Z) : Σ m : ℕ, Z.obj (op (SimplexCategory.mk m)) × Δ.{u} (SimplexCategory.mk m) :=
  ⟨_, (exists_isNF g.2.1 g.2.2).choose_spec.choose,
    (exists_isNF g.2.1 g.2.2).choose_spec.choose_spec.choose⟩

theorem nf_spec (g : Gen Z) : IsNF g.2.1 g.2.2 (nf g).2.1 (nf g).2.2 :=
  (exists_isNF g.2.1 g.2.2).choose_spec.choose_spec.choose_spec

theorem nf_eq_of_isNF (g : Gen Z) {m : ℕ} {w : Z.obj (op (SimplexCategory.mk m))}
    {v : Δ.{u} (SimplexCategory.mk m)} (h : IsNF g.2.1 g.2.2 w v) : nf g = ⟨m, w, v⟩ :=
  isNF_unique (nf_spec g) h

theorem nf_rel' {m n : SimplexCategory} (α : m ⟶ n) (z : Z.obj (op n)) (t : Δ.{u} m) :
    nf ⟨m, Z.map α.op z, t⟩ = nf ⟨n, z, simplexMap α t⟩ :=
  (nf_eq_of_isNF _ (isNF_rel α z t (nf_spec ⟨_, Z.map α.op z, t⟩))).symm

theorem nf_rel {g g' : Gen Z} (h : Rel Z g g') : nf g = nf g' := by
  induction h with
  | mk α z t => exact nf_rel' α z t

theorem nf_eqvGen {g g' : Gen Z} (h : Relation.EqvGen (Rel Z) g g') : nf g = nf g' := by
  induction h with
  | rel _ _ h => exact nf_rel h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Normal forms have degree at most the degree of the generator. -/
theorem IsNF.le {n : SimplexCategory} {z : Z.obj (op n)} {t : Δ.{u} n} {m : ℕ}
    {w : Z.obj (op (SimplexCategory.mk m))} {v : Δ.{u} (SimplexCategory.mk m)}
    (h : IsNF z t w v) : m ≤ n.len := by
  obtain ⟨-, p, μ, hμ, a, γ, hγ, -, -, -, -⟩ := h
  have h1 := SimplexCategory.len_le_of_epi γ
  have h2 := SimplexCategory.len_le_of_mono μ
  simp only [SimplexCategory.len_mk] at h1
  omega

theorem nf_le (g : Gen Z) : (nf g).1 ≤ g.1.len := (nf_spec g).le

/-- A normal form represents the same class, by relations of degree at most that of the generator. -/
theorem mk_of_isNF {n : SimplexCategory} {z : Z.obj (op n)} {t : Δ.{u} n} {m : ℕ}
    {w : Z.obj (op (SimplexCategory.mk m))} {v : Δ.{u} (SimplexCategory.mk m)}
    (h : IsNF z t w v) : mk (Z := Z) n z t = mk (SimplexCategory.mk m) w v := by
  obtain ⟨-, p, μ, hμ, a, γ, hγ, -, rfl, hz, rfl⟩ := h
  rw [← mk_rel, hz, mk_rel]

theorem mk_nf (g : Gen Z) : mk (Z := Z) g.1 g.2.1 g.2.2 = mk _ (nf g).2.1 (nf g).2.2 :=
  mk_of_isNF (nf_spec g)

/-- **Classes in `Q` are normal forms.** -/
theorem mk_eq_iff_nf (g g' : Gen Z) :
    mk (Z := Z) g.1 g.2.1 g.2.2 = mk g'.1 g'.2.1 g'.2.2 ↔ nf g = nf g' := by
  constructor
  · intro h
    exact nf_eqvGen (Quot.eqvGen_exact h)
  · intro h
    rw [mk_nf g, mk_nf g', h]

/-! ### Truncations -/

/-- The class of a generator in the truncation `Q_N`. -/
def mkT (N : ℤ) (n : SimplexCategory) (hn : (n.len : ℤ) ≤ N) (z : Z.obj (op n)) (t : Δ.{u} n) :
    QT Z N :=
  Quot.mk _ ⟨⟨n, hn⟩, z, t⟩

theorem mkT_rel (N : ℤ) {m n : SimplexCategory} (hm : (m.len : ℤ) ≤ N) (hn : (n.len : ℤ) ≤ N)
    (α : m ⟶ n) (z : Z.obj (op n)) (t : Δ.{u} m) :
    mkT N m hm (Z.map α.op z) t = mkT N n hn z (simplexMap α t) :=
  Quot.sound (RelT.mk (m := ⟨m, hm⟩) (n := ⟨n, hn⟩) α z t)

theorem mkT_of_isNF (N : ℤ) {n : SimplexCategory} (hn : (n.len : ℤ) ≤ N) {z : Z.obj (op n)}
    {t : Δ.{u} n} {m : ℕ} {w : Z.obj (op (SimplexCategory.mk m))} {v : Δ.{u} (SimplexCategory.mk m)}
    (h : IsNF z t w v) :
    mkT N n hn z t = mkT N (SimplexCategory.mk m) (le_trans (by exact_mod_cast h.le) hn) w v := by
  obtain ⟨-, p, μ, hμ, a, γ, hγ, -, rfl, hz, rfl⟩ := h
  have hp : (p.len : ℤ) ≤ N := le_trans (by exact_mod_cast SimplexCategory.len_le_of_mono μ) hn
  exact ((mkT_rel N hp hn μ z a).symm.trans (congrArg (fun y => mkT N p hp y a) hz)).trans
    (mkT_rel N hp _ γ w a)

theorem mkT_surjective (N : ℤ) (x : QT Z N) :
    ∃ n hn z t, mkT (Z := Z) N n hn z t = x := by
  obtain ⟨⟨⟨n, hn⟩, z, t⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨n, hn, z, t, rfl⟩

theorem truncToQ_mkT (N : ℤ) (n : SimplexCategory) (hn : (n.len : ℤ) ≤ N) (z : Z.obj (op n))
    (t : Δ.{u} n) : truncToQ Z N (mkT N n hn z t) = mk n z t := rfl

theorem mkT_congr_sigma (N : ℤ) {m m' : ℕ} {w : Z.obj (op (SimplexCategory.mk m))}
    {v : Δ.{u} (SimplexCategory.mk m)} {w' : Z.obj (op (SimplexCategory.mk m'))}
    {v' : Δ.{u} (SimplexCategory.mk m')}
    (e : (⟨m, w, v⟩ : Σ m : ℕ, Z.obj (op (SimplexCategory.mk m)) × Δ.{u} (SimplexCategory.mk m)) =
      ⟨m', w', v'⟩) (h h') : mkT N (SimplexCategory.mk m) h w v = mkT N (SimplexCategory.mk m') h' w' v' := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h2)
  rfl

/-- **The truncation `Q_N → Q` is injective.** -/
theorem truncToQ_injective (N : ℤ) : Function.Injective (truncToQ Z N) := by
  intro x x' h
  obtain ⟨n, hn, z, t, rfl⟩ := mkT_surjective N x
  obtain ⟨n', hn', z', t', rfl⟩ := mkT_surjective N x'
  rw [truncToQ_mkT, truncToQ_mkT] at h
  have hnf := (mk_eq_iff_nf (Z := Z) ⟨n, z, t⟩ ⟨n', z', t'⟩).1 h
  rw [mkT_of_isNF N hn (nf_spec ⟨n, z, t⟩), mkT_of_isNF N hn' (nf_spec ⟨n', z', t'⟩)]
  exact mkT_congr_sigma N hnf _ _

/-! ### Generators on the attaching subspace -/

theorem not_interior_of_mem_bdry {n : SimplexCategory} {t : Δ.{u} n} (ht : t ∈ bdry n) :
    ¬ Interior t := by
  rintro h
  obtain ⟨i, hi⟩ := ht
  exact (h i).ne' hi

/-- Normal forms of generators in `Zₙ × ∂Δⁿ` have degree `< n`. -/
theorem IsNF.lt_of_bdry {n : SimplexCategory} {z : Z.obj (op n)} {t : Δ.{u} n} {m : ℕ}
    {w : Z.obj (op (SimplexCategory.mk m))} {v : Δ.{u} (SimplexCategory.mk m)}
    (h : IsNF z t w v) (ht : t ∈ bdry n) : m < n.len := by
  obtain ⟨-, p, μ, hμ, a, γ, hγ, ha, rfl, -, -⟩ := h
  have h1 := SimplexCategory.len_le_of_epi γ
  have h2 := SimplexCategory.len_le_of_mono μ
  simp only [SimplexCategory.len_mk] at h1
  rcases lt_or_eq_of_le h2 with h3 | h3
  · omega
  · exfalso
    have hiso : IsIso μ := by
      haveI : Epi μ := by
        rw [SimplexCategory.epi_iff_surjective]
        have hinj := SimplexCategory.mono_iff_injective.1 hμ
        exact (Finite.injective_iff_surjective_of_equiv (Fin.castOrderIso (by omega)).toEquiv).1
          hinj
      exact isIso_of_mono_of_epi μ
    apply not_interior_of_mem_bdry ht
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, μ i = j :=
      SimplexCategory.epi_iff_surjective.1 (inferInstance : Epi μ) j
    rw [coord_mono_apply]
    exact ha i

/-- Normal forms of generators in `Lₙ × Δⁿ` have degree `< n`. -/
theorem nf_lt_of_degen {n : ℕ} {z : Z.obj (op (SimplexCategory.mk n))} (hz : z ∈ degenUnion Z n)
    (t : Δ.{u} (SimplexCategory.mk n)) : (nf ⟨SimplexCategory.mk n, z, t⟩).1 < n := by
  obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, rfl⟩ := hα
  have := nf_rel (Rel.mk α.hom y t)
  rw [this]
  have h1 := nf_le ⟨_, y, simplexMap α.hom t⟩
  have h2 := α.lt
  simp only [SimplexCategory.len_mk] at h1
  omega

theorem nf_lt_of_bdry {n : ℕ} (z : Z.obj (op (SimplexCategory.mk n)))
    {t : Δ.{u} (SimplexCategory.mk n)} (ht : t ∈ bdry _) :
    (nf ⟨SimplexCategory.mk n, z, t⟩).1 < n :=
  (nf_spec ⟨SimplexCategory.mk n, z, t⟩).lt_of_bdry ht

end StableAdams.SimplicialSpaceRealization
