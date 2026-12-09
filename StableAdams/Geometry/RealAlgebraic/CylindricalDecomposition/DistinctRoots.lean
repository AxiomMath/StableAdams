module

public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.Delineable
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.RootContinuity

@[expose] public section

/-!
# The number of distinct roots as polynomial conditions on the coefficients

`distPoly d k = ∑_{S ⊆ Fin d, |S| = k} ∏_{(i,j) ∈ S.offDiag} (X i - X j)` is symmetric. At an
enumeration `z` of `d` complex numbers it vanishes for every `k` above the number of distinct
values of `z` and is nonzero at that number (`card_image_eq_iff`). By the fundamental theorem of
symmetric polynomials it is a polynomial `distG d k` in the elementary symmetric functions, so by
Vieta the number of distinct complex roots of a real polynomial `p` of degree `d` is `m` iff
`distG d m` is nonzero and every `distG d k`, `k > m`, vanishes at the normalized coefficient
vector `vietaR p` (`card_cRoots_eq_iff`).
-/

noncomputable section

open MvPolynomial Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

variable (d : ℕ)

/-- The product of the differences over ordered pairs of distinct indices of `S`. -/
def offDiagProd (S : Finset (Fin d)) : MvPolynomial (Fin d) ℝ :=
  ∏ q ∈ S.offDiag, (X q.1 - X q.2)

/-- The symmetric distinctness polynomial of degree-`k` subsets. -/
def distPoly (k : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ S ∈ (univ : Finset (Fin d)).powersetCard k, offDiagProd d S

lemma rename_offDiagProd (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)) :
    rename σ (offDiagProd d S) = offDiagProd d (S.map σ.toEmbedding) := by
  classical
  simp only [offDiagProd, map_prod, map_sub, rename_X]
  refine Finset.prod_nbij' (fun q => (σ q.1, σ q.2)) (fun q => (σ.symm q.1, σ.symm q.2)) ?_ ?_
    ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_offDiag, Finset.mem_map_equiv] at hq ⊢
    simp [hq.1, hq.2.1, hq.2.2]
  · intro q hq
    simp only [Finset.mem_offDiag, Finset.mem_map_equiv] at hq ⊢
    refine ⟨hq.1, hq.2.1, fun h => hq.2.2 (by simpa using congrArg σ h)⟩
  · intro q _; simp
  · intro q _; simp
  · intro q _; rfl

lemma distPoly_isSymmetric (k : ℕ) : (distPoly d k).IsSymmetric := by
  classical
  intro σ
  simp only [distPoly, map_sum, rename_offDiagProd]
  refine Finset.sum_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro S _; ext; simp
  · intro S _; ext; simp
  · intro S _; rfl

lemma aeval_offDiagProd (z : Fin d → ℂ) (S : Finset (Fin d)) :
    aeval z (offDiagProd d S) = ∏ q ∈ S.offDiag, (z q.1 - z q.2) := by
  simp [offDiagProd, map_prod]

lemma aeval_offDiagProd_of_not_injOn {z : Fin d → ℂ} {S : Finset (Fin d)}
    (h : ¬ Set.InjOn z S) : aeval z (offDiagProd d S) = 0 := by
  rw [aeval_offDiagProd]
  simp only [Set.InjOn, not_forall] at h
  obtain ⟨a, ha, b, hb, hab, hne⟩ := h
  exact Finset.prod_eq_zero (i := (a, b)) (Finset.mem_offDiag.2 ⟨ha, hb, hne⟩) (by simp [hab])

lemma aeval_offDiagProd_of_injOn [DecidableEq ℂ] {z : Fin d → ℂ} {S : Finset (Fin d)}
    (h : Set.InjOn z S) :
    aeval z (offDiagProd d S) = ∏ q ∈ (S.image z).offDiag, (q.1 - q.2) := by
  classical
  rw [aeval_offDiagProd]
  have himg : (S.image z).offDiag = S.offDiag.image (Prod.map z z) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_image, Prod.map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hne⟩
      exact ⟨i, j, ⟨hi, hj, fun hij => hne (hij ▸ rfl)⟩, rfl, rfl⟩
    · rintro ⟨i, j, ⟨hi, hj, hne⟩, rfl, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, fun hz => hne (h hi hj hz)⟩
  rw [himg, Finset.prod_image]
  · rfl
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
    simp only [Finset.coe_offDiag, Set.mem_offDiag, Finset.mem_coe] at hij hij'
    simp only [Prod.map, Prod.mk.injEq] at heq
    rw [h hij.1 hij'.1 heq.1, h hij.2.1 hij'.2.1 heq.2]

/-- Above the number of distinct values the distinctness polynomial vanishes. -/
lemma aeval_distPoly_eq_zero [DecidableEq ℂ] (z : Fin d → ℂ) {k : ℕ}
    (hk : (univ.image z).card < k) : aeval z (distPoly d k) = 0 := by
  rw [distPoly, map_sum]
  refine Finset.sum_eq_zero fun S hS => aeval_offDiagProd_of_not_injOn d fun hinj => ?_
  have h1 := Finset.card_image_of_injOn hinj
  have h2 : (S.image z).card ≤ (univ.image z).card :=
    Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
  rw [(Finset.mem_powersetCard.1 hS).2] at h1
  omega

/-- At the number of distinct values the distinctness polynomial is nonzero. -/
lemma aeval_distPoly_ne_zero [DecidableEq ℂ] (z : Fin d → ℂ) :
    aeval z (distPoly d (univ.image z).card) ≠ 0 := by
  classical
  set D := univ.image z
  set c : ℂ := ∏ q ∈ D.offDiag, (q.1 - q.2)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => sub_ne_zero.2 (Finset.mem_offDiag.1 hq).2.2
  have hterm : ∀ S ∈ (univ : Finset (Fin d)).powersetCard D.card,
      aeval z (offDiagProd d S) = if Set.InjOn z S then c else 0 := by
    intro S hS
    split_ifs with hinj
    · rw [aeval_offDiagProd_of_injOn d hinj]
      have hsub : S.image z ⊆ D := Finset.image_subset_image (Finset.subset_univ _)
      have hcard : (S.image z).card = D.card := by
        rw [Finset.card_image_of_injOn hinj, (Finset.mem_powersetCard.1 hS).2]
      rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]
    · exact aeval_offDiagProd_of_not_injOn d hinj
  rw [distPoly, map_sum, Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_ne_zero ?_ hc
  -- a set of representatives of the distinct values
  have hpre : ∀ v ∈ D, ∃ i, z i = v := fun v hv => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hv; exact ⟨i, hi⟩
  choose g hg using hpre
  set S₀ := D.attach.image fun v => g v.1 v.2
  have hginj : Function.Injective fun v : D => g v.1 v.2 := fun v w h => by
    apply Subtype.ext
    rw [← hg v.1 v.2, ← hg w.1 w.2]
    exact congrArg z h
  have hS₀ : S₀ ∈ ((univ : Finset (Fin d)).powersetCard D.card).filter
      (fun S : Finset (Fin d) => Set.InjOn z (S : Set (Fin d))) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_attach]
    · intro i hi j hj hij
      simp only [S₀, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi hj
      obtain ⟨v, -, rfl⟩ := hi
      obtain ⟨w, -, rfl⟩ := hj
      rw [hg v.1 v.2, hg w.1 w.2] at hij
      rw [show v = w from Subtype.ext hij]
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hS₀)

/-- **The number of distinct values by distinctness polynomials.** -/
theorem card_image_eq_iff [DecidableEq ℂ] (z : Fin d → ℂ) (m : ℕ) :
    (univ.image z).card = m ↔
      aeval z (distPoly d m) ≠ 0 ∧ ∀ k, m < k → aeval z (distPoly d k) = 0 := by
  constructor
  · rintro rfl
    exact ⟨aeval_distPoly_ne_zero d z, fun k hk => aeval_distPoly_eq_zero d z hk⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (univ.image z).card m with h | h | h
    · exact absurd (aeval_distPoly_eq_zero d z h) h1
    · exact h
    · exact absurd (h2 _ h) (aeval_distPoly_ne_zero d z)

/-- The distinctness polynomial in the elementary symmetric functions. -/
def distG (k : ℕ) : MvPolynomial (Fin d) ℝ :=
  (esymmAlgHom_fin_surjective ℝ (le_refl d)
    ⟨distPoly d k, (mem_symmetricSubalgebra _).2 (distPoly_isSymmetric d k)⟩).choose

lemma aeval_esymm_distG (k : ℕ) :
    aeval (fun i : Fin d => esymm (Fin d) ℝ (i + 1)) (distG d k) = distPoly d k := by
  have := (esymmAlgHom_fin_surjective ℝ (le_refl d)
    ⟨distPoly d k, (mem_symmetricSubalgebra _).2 (distPoly_isSymmetric d k)⟩).choose_spec
  have h := congrArg Subtype.val this
  rw [esymmAlgHom_apply] at h
  exact h

lemma aeval_distPoly_eq (z : Fin d → ℂ) (k : ℕ) :
    aeval z (distPoly d k) =
      aeval (fun i : Fin d => (univ.val.map z).esymm (i + 1)) (distG d k) := by
  rw [← aeval_esymm_distG, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [aeval_esymm_eq_multiset_esymm]

/-- The normalized coefficient vector `((-1)^(i+1) a_{d-i-1} / a_d)_i` of a polynomial. -/
def vieta {K : Type*} [Field K] (p : Polynomial K) (d : ℕ) : Fin d → K :=
  fun i => (-1) ^ (i.1 + 1) * p.coeff (d - (i.1 + 1)) / p.leadingCoeff

lemma esymm_roots_eq_vieta {p : Polynomial ℂ} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree = d)
    (i : Fin d) : p.roots.esymm (i.1 + 1) = vieta p d i := by
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hle : d - (i.1 + 1) ≤ p.natDegree := by omega
  have h := Polynomial.coeff_eq_esymm_roots_of_card hcard hle
  have hsub : p.natDegree - (d - (i.1 + 1)) = i.1 + 1 := by omega
  rw [hsub] at h
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  rw [vieta, h]
  field_simp
  rw [← pow_mul, mul_comm (i.1 + 1) 2, pow_mul]
  simp

/-- **Distinct complex roots by coefficient conditions** (complex polynomials). -/
theorem card_roots_toFinset_eq_iff {p : Polynomial ℂ} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree = d)
    (m : ℕ) : p.roots.toFinset.card = m ↔
      aeval (vieta p d) (distG d m) ≠ 0 ∧ ∀ k, m < k → aeval (vieta p d) (distG d k) = 0 := by
  classical
  have hcard : Multiset.card p.roots = d := IsAlgClosed.card_roots_eq_natDegree.trans hd
  set z := enum p.roots hcard
  have hz : univ.val.map z = p.roots := map_enum _ _
  have himg : univ.image z = p.roots.toFinset := by
    rw [← hz]; rfl
  have hv : (fun i : Fin d => (univ.val.map z).esymm (i.1 + 1)) = vieta p d := by
    funext i; rw [hz]; exact esymm_roots_eq_vieta hp hd i
  have := card_image_eq_iff d z m
  rw [himg] at this
  simp only [aeval_distPoly_eq, hv] at this
  exact this

/-- The normalized real coefficient vector. -/
abbrev vietaR (p : Polynomial ℝ) (d : ℕ) : Fin d → ℝ := vieta p d

lemma vieta_pC (p : Polynomial ℝ) (d : ℕ) :
    vieta (pC p) d = fun i => (vietaR p d i : ℂ) := by
  funext i
  simp only [vieta, pC_coeff, Polynomial.leadingCoeff, pC_natDegree]
  push_cast
  rfl

/-- **Distinct complex roots of a real polynomial by real coefficient conditions.** -/
theorem card_cRoots_eq_iff {p : Polynomial ℝ} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree = d)
    (m : ℕ) : (cRoots p).card = m ↔
      eval (vietaR p d) (distG d m) ≠ 0 ∧ ∀ k, m < k → eval (vietaR p d) (distG d k) = 0 := by
  have h := card_roots_toFinset_eq_iff (pC_ne_zero hp) (by rw [pC_natDegree, hd]) m
  have hc : ∀ k, aeval (vieta (pC p) d) (distG d k) = ((eval (vietaR p d) (distG d k) : ℝ) : ℂ) := by
    intro k
    rw [vieta_pC]
    induction distG d k using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, Complex.ofReal_mul]
  simp only [hc, ne_eq, Complex.ofReal_eq_zero] at h
  exact h

end StableAdams.ConnectiveComplexKTheory.SingularLocal
