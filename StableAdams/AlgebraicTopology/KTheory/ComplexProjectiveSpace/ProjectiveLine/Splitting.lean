module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.FreeSummand
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.OfProjectionFamily
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Picard
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.NowhereZeroSection
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneHomotopy
import StableAdams.AlgebraicTopology.KTheory.LineBundle.NowhereZeroSection
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Orthogonal splittings of families and the classes of `ℂP¹`

* `sumFam p q`: the sum of orthogonal projection families; `good_sumS`; `homS`, **`isoSum`**: the family `p + q` is
  isomorphic to the family of the Whitney sum `clsOf p ⊕ clsOf q`; **`vectS_split`**:
  `⟦clsOf (p + q)⟧ = ⟦clsOf p⟧ + ⟦clsOf q⟧` in `VectS X`;
* **`split_line`**: on `ℂP¹`, a class of constant rank `n ≥ 2` is `1 + ⟦g⟧` with `g` of rank `n - 1` (`exists_section_rank`, normalisation, `p = vvᴴ + (p - vvᴴ)`);
* **`vectS_eq_line_add`**, **`vectS_eq_hopf_zpow`**: every class of constant rank `n ≥ 1` on `ℂP¹` is
  `(n - 1) + H^k` for some `k : ℤ` (with `line_eq_hopf_zpow`).
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap

variable {X : Type} [TopologicalSpace X] {N : ℕ}

theorem qp_zero {P Q : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : P * Q = 0) : Q * P = 0 := by
  have := congrArg conjTranspose h
  rwa [conjTranspose_mul, herm_of_proj hP, herm_of_proj hQ, conjTranspose_zero] at this

theorem isStarProjection_add {P Q : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : P * Q = 0) : IsStarProjection (P + Q) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq, h, qp_zero hP hQ h, add_zero,
      zero_add]
  · rw [star_add, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]

/-- The sum of orthogonal families. -/
def sumFam (p q : ProjectionFamily X (Fin N)) (h : ∀ x, p x * q x = 0) : ProjectionFamily X (Fin N) where
  toFun x := p x + q x
  continuous_toFun := p.continuous.add q.continuous
  isProjection x := isStarProjection_add (p.isStarProjection x) (q.isStarProjection x) (h x)

theorem sumFam_apply (p q : ProjectionFamily X (Fin N)) (h : ∀ x, p x * q x = 0) (x : X) :
    sumFam p q h x = p x + q x := rfl

/-- Entries of a family, extended by zero. -/
def pE (p : ProjectionFamily X (Fin N)) (x : X) (a b : ℕ) : ℂ :=
  if h : a < N ∧ b < N then p x ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem pE_fin (p : ProjectionFamily X (Fin N)) (x : X) {a : ℕ} (ha : a < N) (b : Fin N) :
    pE p x a b = p x ⟨a, ha⟩ b := by
  unfold pE; rw [dite_eq_left ⟨ha, b.2⟩]

theorem clsOf_entry (p : ProjectionFamily X (Fin N)) (x : X) : (clsOf p x).2.1 = pE p x := by
  funext a b
  show padG (p x).rank N ⟨p x, p.isStarProjection x, rfl⟩ a b = _
  unfold padG pE
  by_cases ha : a < N <;> by_cases hb : b < N <;> simp [ha, hb]

theorem good_sumS [CompactSpace X] {f g : C(X, MS)} (hf : Good f N) (hg : Good g N) : Good (sumS f g) (N * 2) := fun x r hr => by
  obtain ⟨P, hP⟩ := hf x _ rfl
  obtain ⟨Q, hQ⟩ := hg x _ rfl
  subst hr
  refine ⟨ilGrass P Q, ?_⟩
  show _ = padG ((f x).1 + (g x).1) (N * 2) (ilGrass P Q)
  rw [padG_ilGrass, ← hP, ← hQ]
  rfl

/-- The rows of the isomorphism `p + q ≅ p ⊕ q`. -/
def homE (p q : ProjectionFamily X (Fin N)) (x : X) (i j : ℕ) : ℂ :=
  if i % 2 = 0 then pE p x (i / 2) j else pE q x (i / 2) j

theorem homE_even (p q : ProjectionFamily X (Fin N)) (x : X) (a j : ℕ) : homE p q x (2 * a) j = pE p x a j := by
  unfold homE; rw [ite_eq_left (by omega)]; congr 1; omega

theorem homE_odd (p q : ProjectionFamily X (Fin N)) (x : X) (a j : ℕ) :
    homE p q x (2 * a + 1) j = pE q x a j := by
  unfold homE; rw [ite_eq_right (by omega)]; congr 1; omega

theorem sum_two_mul (F : ℕ → ℂ) : ∀ n : ℕ, ∑ i ∈ Finset.range (n * 2), F i =
    ∑ a ∈ Finset.range n, (F (2 * a) + F (2 * a + 1))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ (fun a => F (2 * a) + F (2 * a + 1)), ← sum_two_mul F n,
      show (n + 1) * 2 = n * 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * n = n * 2 by ring, add_assoc]

theorem pE_fin2 (p : ProjectionFamily X (Fin N)) (x : X) {a b : ℕ} (ha : a < N) (hb : b < N) :
    pE p x a b = p x ⟨a, ha⟩ ⟨b, hb⟩ := by
  unfold pE; rw [dite_eq_left ⟨ha, hb⟩]

theorem sum_mul_star {P Q : Matrix (Fin N) (Fin N) ℂ} (hQ : IsStarProjection Q) (a b : Fin N) :
    ∑ j, P a j * star (Q b j) = (P * Q) a b := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conjTranspose_apply, herm_of_proj hQ]

theorem sum_star_mul {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) (j j' : Fin N) :
    ∑ a : Fin N, star (P a j) * P a j' = P j j' := by
  have e : Pᴴ * P = P := by rw [herm_of_proj hP, hP.isIdempotentElem.eq]
  have := congrFun (congrFun e j) j'
  rw [Matrix.mul_apply] at this
  simpa [conjTranspose_apply] using this

theorem sum_pE (p q : ProjectionFamily X (Fin N)) (x : X) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ j : Fin N, pE p x a j * star (pE q x b j) = (p x * q x) ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [pE_fin p x ha, pE_fin q x hb]
  exact sum_mul_star (q.isStarProjection x) _ _

/-- **`p + q ≅ p ⊕ q`.** -/
def isoSum [CompactSpace X] (p q : ProjectionFamily X (Fin N)) (h : ∀ x, p x * q x = 0) :
    ProjectionIso (sumFam p q h) (famOf (sumS (clsOf p) (clsOf q)) (N * 2) (good_sumS (good_clsOf p) (good_clsOf q)))
    where
  hom x := Matrix.of fun (i : Fin (N * 2)) (j : Fin N) => homE p q x i j
  continuous_hom := continuous_matrix fun i j => by
    simp only [Matrix.of_apply, homE, pE]
    split_ifs
    · exact p.continuous.matrix_elem _ _
    · exact continuous_const
    · exact q.continuous.matrix_elem _ _
    · exact continuous_const
  adjoint_mul x := by
    ext j j'
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => star (homE p q x i j) * homE p q x i j') (N * 2), sum_two_mul]
    simp only [homE_even, homE_odd, Finset.sum_add_distrib]
    rw [← Fin.sum_univ_eq_sum_range (fun a => star (pE p x a j) * pE p x a j') N,
      ← Fin.sum_univ_eq_sum_range (fun a => star (pE q x a j) * pE q x a j') N]
    simp only [pE_fin p x (Fin.is_lt _), pE_fin q x (Fin.is_lt _), Fin.eta]
    rw [sum_star_mul (p.isStarProjection x), sum_star_mul (q.isStarProjection x), sumFam_apply, Matrix.add_apply]
  mul_adjoint x := by
    ext i i'
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    change _ = (sumS (clsOf p) (clsOf q) x).2.1 i i'
    change _ = ilGfun (clsOf p x).2.1 (clsOf q x).2.1 i i'
    rw [clsOf_entry, clsOf_entry]
    have hi : (i : ℕ) / 2 < N := by have := i.2; omega
    have hi' : (i' : ℕ) / 2 < N := by have := i'.2; omega
    unfold ilGfun homE
    by_cases h1 : (i : ℕ) % 2 = 0 <;> by_cases h2 : (i' : ℕ) % 2 = 0 <;> simp only [h1, h2, ↓reduceIte]
    · rw [sum_pE p p x hi hi', (p.isStarProjection x).isIdempotentElem.eq, pE_fin2 p x hi hi']
    · rw [sum_pE p q x hi hi', h x, Matrix.zero_apply]
    · rw [sum_pE q p x hi hi', qp_zero (p.isStarProjection x) (q.isStarProjection x) (h x), Matrix.zero_apply]
    · rw [sum_pE q q x hi hi', (q.isStarProjection x).isIdempotentElem.eq, pE_fin2 q x hi hi']

/-- **Orthogonal sums of families are sums of classes.** -/
theorem vectS_split [CompactSpace X] (p q : ProjectionFamily X (Fin N)) (h : ∀ x, p x * q x = 0) :
    (⟦clsOf (sumFam p q h)⟧ : VectS X) = ⟦clsOf p⟧ + ⟦clsOf q⟧ := by
  rw [vectS_eq_of_iso (isoSum p q h), clsOf_famOf]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open ProjectionFamilyClassifyingMap Hopf

theorem rank_eq_of_trace_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsStarProjection A) {r : ℕ}
    (h : A.trace = r) : A.rank = r := by
  have := trace_proj ⟨A, hA⟩
  rw [h] at this
  exact_mod_cast this.symm

/-- **A class of constant rank `n ≥ 2` on `ℂP¹` splits off a trivial line.** -/
theorem split_line {n : ℕ} (hn : 2 ≤ n) {f : C(Grass 1 2, MS)} (hf : ∀ x, (f x).1 = n) :
    ∃ g : C(Grass 1 2, MS), (∀ x, (g x).1 = n - 1) ∧ (⟦f⟧ : VectS (Grass 1 2)) = 1 + ⟦g⟧ := by
  obtain ⟨N, hN, s, hs, hfix⟩ := exists_section_rank hn hf
  -- normalisation
  let r : Grass 1 2 → ℝ := fun x => ∑ i, Complex.normSq (s x i)
  have hrpos : ∀ x, 0 < r x := fun x => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hfix x).2
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (Finset.single_le_sum (f := fun i => Complex.normSq (s x i)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i))
  have hrc : Continuous r := continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp ((continuous_apply i).comp hs)
  let c : Grass 1 2 → ℂ := fun x => (((Real.sqrt (r x))⁻¹ : ℝ) : ℂ)
  have hcc : Continuous c := Complex.continuous_ofReal.comp
    ((Real.continuous_sqrt.comp hrc).inv₀ fun x => (Real.sqrt_pos.2 (hrpos x)).ne')
  let v : Grass 1 2 → Fin N → ℂ := fun x => c x • s x
  have hvc : Continuous v := hcc.smul hs
  have hv1 : ∀ x, star (v x) ⬝ᵥ v x = 1 := fun x => by
    simp only [v, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hs2 : star (s x) ⬝ᵥ s x = ((r x : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, r]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [← Complex.mul_conj, mul_comm]; rfl
    rw [hs2]
    have hsc : star (c x) = c x := Complex.conj_ofReal _
    rw [hsc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (hrpos x).le, inv_mul_cancel₀ (hrpos x).ne', Complex.ofReal_one]
  have hvfix : ∀ x, matF f N x *ᵥ v x = v x := fun x => by
    simp only [v, mulVec_smul, (hfix x).1]
  have hv0 : ∀ x, v x ≠ 0 := fun x h0 => by
    have := hv1 x; rw [h0] at this; simp at this
  -- the two pieces
  have hFP : ∀ x, IsStarProjection (matF f N x) := isStarProjection_matF hN
  have hFh : ∀ x, (matF f N x)ᴴ = matF f N x := fun x => herm_of_proj (hFP x)
  let L : Grass 1 2 → Matrix (Fin N) (Fin N) ℂ := fun x => vecMulVec (v x) (star (v x))
  have hLc : Continuous L := continuous_matrix fun i j =>
    ((continuous_apply i).comp hvc).mul (((continuous_apply j).comp hvc).star)
  have hLL : ∀ x, L x * L x = L x := fun x => by
    simp only [L]; rw [vecMulVec_mul_vecMulVec, hv1 x, one_smul]
  have hLh : ∀ x, (L x)ᴴ = L x := fun x => by
    simp only [L]; rw [conjTranspose_vecMulVec, star_star]
  have hLP : ∀ x, IsStarProjection (L x) := fun x => isStarProjection_iff'.mpr ⟨hLL x, by
    rw [star_eq_conjTranspose, hLh x]⟩
  have hFL : ∀ x, matF f N x * L x = L x := fun x => by
    simp only [L]; rw [Matrix.mul_vecMulVec, hvfix x]
  have hLF : ∀ x, L x * matF f N x = L x := fun x => by
    have := congrArg conjTranspose (hFL x)
    rwa [conjTranspose_mul, hLh x, hFh x] at this
  have hRP : ∀ x, IsStarProjection (matF f N x - L x) := fun x => isStarProjection_iff'.mpr ⟨by
    rw [sub_mul, mul_sub, mul_sub, (hFP x).isIdempotentElem.eq, hFL x, hLF x, hLL x]; abel, by
    rw [star_sub, (hFP x).isSelfAdjoint.star_eq, (hLP x).isSelfAdjoint.star_eq]⟩
  let pL : ProjectionFamily (Grass 1 2) (Fin N) := ⟨L, hLc, hLP⟩
  let pR : ProjectionFamily (Grass 1 2) (Fin N) := ⟨fun x => matF f N x - L x,
    (continuous_matF f N).sub hLc, hRP⟩
  have horth : ∀ x, pL x * pR x = 0 := fun x => by
    change L x * (matF f N x - L x) = 0
    rw [mul_sub, hLF x, hLL x, sub_self]
  have hsum : sumFam pL pR horth = famOf f N hN :=
    ProjectionFamily.ext fun x => by
      change L x + (matF f N x - L x) = matF f N x
      abel
  have hsplit := vectS_split pL pR horth
  rw [hsum, clsOf_famOf] at hsplit
  -- traces and ranks
  have htrL : ∀ x, (L x).trace = 1 := fun x => by
    simp only [L]; rw [trace_vecMulVec, dotProduct_comm, hv1 x]
  have htrF : ∀ x, (matF f N x).trace = n := fun x => by
    obtain ⟨Q, hQ⟩ := hN x n (hf x)
    rw [matF_eq hQ, trace_proj ⟨Q.1, Q.2.1⟩, Q.2.2]
  refine ⟨clsOf pR, fun x => ?_, ?_⟩
  · change (pR x).rank = n - 1
    refine rank_eq_of_trace_eq _ (hRP x) ?_
    rw [trace_sub, htrF, htrL]
    push_cast [show 1 ≤ n by omega]
    ring
  · rw [hsplit]
    congr 1
    -- the line part is trivial
    have hr1 : ∀ x, (clsOf pL x).1 = 1 := fun x => by
      change (L x).rank = 1
      exact rank_eq_of_trace_eq _ (hLP x) (by rw [htrL]; simp)
    refine eq_one_of_section hr1 (good_clsOf pL) v hvc (fun x => ?_) hv0
    have e : matF (clsOf pL) N x = L x := by
      have := congrArg (fun p : ProjectionFamily (Grass 1 2) (Fin N) => p x) (famOf_clsOf pL)
      exact this
    rw [e]
    simp only [L]
    rw [vecMulVec_mulVec', hv1 x, one_smul]

/-- **Every class of constant rank `n ≥ 1` on `ℂP¹` is `(n - 1) + L` for a line `L`.** -/
theorem vectS_eq_line_add : ∀ {n : ℕ}, 1 ≤ n → ∀ {f : C(Grass 1 2, MS)}, (∀ x, (f x).1 = n) →
    ∃ L : VectS (Grass 1 2), IsLine L ∧ (⟦f⟧ : VectS (Grass 1 2)) = ((n - 1 : ℕ) : VectS (Grass 1 2)) + L
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, f, hf => ⟨⟦f⟧, fun x => hf x, by simp⟩
  | n + 2, _, f, hf => by
    obtain ⟨g, hg, hfg⟩ := split_line (by omega) hf
    obtain ⟨L, hL, hgL⟩ := vectS_eq_line_add (n := n + 1) (by omega) hg
    refine ⟨L, hL, ?_⟩
    rw [hfg, hgL, ← add_assoc]
    congr 1
    push_cast
    ring

/-- **Every class of constant rank `n ≥ 1` on `ℂP¹` is `(n - 1) + Hᵏ`.** -/
theorem vectS_eq_hopf_zpow {n : ℕ} (hn : 1 ≤ n) {f : C(Grass 1 2, MS)} (hf : ∀ x, (f x).1 = n) :
    ∃ k : ℤ, (⟦f⟧ : VectS (Grass 1 2)) =
      ((n - 1 : ℕ) : VectS (Grass 1 2)) + ((hopfUnit ^ k : (VectS (Grass 1 2))ˣ) : VectS (Grass 1 2)) := by
  obtain ⟨L, hL, h⟩ := vectS_eq_line_add hn hf
  exact ⟨-degL L hL, by rw [h, ← line_eq_hopf_zpow hL]⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
