module

public import StableAdams.AlgebraicTopology.KTheory.LineBundle.Determinant
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.ToProjectionFamily
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneHomotopy
import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionPi0
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Line classes are invertible; the determinant `K⁰(X) → Pic(X)`

* `conjFam p`: the entrywise conjugate of a projection family (a projection family of the same ranks);
* `wv`, `sum_wv`: the unit vector `w = N^{-1/2} ∑_{a < N} e_{pair(a,a)}` at a stage `M ≥ N²`, and `Qw = w wᴴ`;
* `trace_kron_Q`: for a rank-one projection `A` at the stage `N`, `tr((A ⊗ Ā) · Qw) = N⁻¹ tr(A Aᴴ) = N⁻¹ ≠ 0`;
* **`exists_inv_line`**: every line class `L` has an inverse line class `L'` with `L · L' = 1` (`clsOf_homotopic_rankOne` from `L ⊗ L̄` to the constant `Qw`, and path connectivity of `G∞(1)`);
* **`detU : VectS X → (VectS X)ˣ`**, the determinant as a unit, and **`detK : KZeroS X →+ Additive (VectS X)ˣ`**,
  its extension to the Grothendieck group (Whitney `detS_add`), with `detK_of`;
* **`hopf_pow_eq_one_of_bott_torsion`**: if `k • bott = 0` in `K⁰(ℂP¹)` then `Hᵏ = 1` in `VectS (ℂP¹)`; the
  infinite order of the reduced Hopf class is thereby reduced to the unstable statement that no tensor power `Hᵏ`,
  `k ≥ 1`, of the Hopf line is trivial.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace ProjectionFamilyClassifyingMap

variable {X : Type} [TopologicalSpace X] {N : ℕ}

/-! ### Conjugate families -/

theorem conj_proj {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsStarProjection A) :
    IsStarProjection (A.map (starRingEnd ℂ)) := by
  have hAA : A * A = A := hA.isIdempotentElem.eq
  have hAh := herm_of_proj hA
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · change A.map (starRingEnd ℂ) * A.map (starRingEnd ℂ) = A.map (starRingEnd ℂ)
    rw [← Matrix.map_mul, hAA]
  · rw [star_eq_conjTranspose]
    ext i j
    have := congrFun (congrFun hAh j) i
    rw [conjTranspose_apply] at this
    simp only [conjTranspose_apply, Matrix.map_apply, ← this]
    simp

theorem trace_map_conj (A : Matrix (Fin N) (Fin N) ℂ) : trace (A.map (starRingEnd ℂ)) = starRingEnd ℂ (trace A) := by
  simp [trace, map_sum]

theorem rank_conj {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsStarProjection A) {r : ℕ} (hr : A.rank = r) :
    (A.map (starRingEnd ℂ)).rank = r := by
  have h1 := rank_eq_trace (conj_proj hA).isIdempotentElem
  have h2 := rank_eq_trace hA.isIdempotentElem
  rw [trace_map_conj, ← h2, hr, map_natCast] at h1
  exact_mod_cast h1

/-- The conjugate family. -/
def conjFam (p : ProjectionFamily X (Fin N)) : ProjectionFamily X (Fin N) where
  toFun x := (p x).map (starRingEnd ℂ)
  continuous_toFun := continuous_matrix fun i j => (p.continuous.matrix_elem i j).star
  isProjection x := conj_proj (p.isStarProjection x)

/-! ### The diagonal unit vector -/

/-- `N^{-1/2}`. -/
def cN (N : ℕ) : ℂ := ((Real.sqrt N)⁻¹ : ℝ)

theorem cN_sq {N : ℕ} (hN : 1 ≤ N) : cN N * cN N = (N : ℂ)⁻¹ := by
  unfold cN
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

theorem star_cN (N : ℕ) : star (cN N) = cN N := Complex.conj_ofReal _

/-- The diagonal set `{pair(a,a) | a < N}`. -/
def diagS (N : ℕ) : Finset ℕ := (Finset.range N).image fun a => Nat.pair a a

/-- The coordinates of `w`. -/
def wv (N : ℕ) (i : ℕ) : ℂ := if i ∈ diagS N then cN N else 0

theorem pair_diag_inj : Injective fun a : ℕ => Nat.pair a a := fun a b h => (Nat.pair_eq_pair.1 h).1

/-- The diagonal coordinate `pair(a,a)` at the stage `M`. -/
def dI {M : ℕ} (hM : N * N ≤ M) (a : Fin N) : Fin M :=
  ⟨Nat.pair a a, by have := pair_lt_sq (K := N) a.2 a.2; omega⟩

theorem sum_wv {M : ℕ} (hM : N * N ≤ M) (F : Fin M → ℂ) :
    ∑ i, F i * wv N i = cN N * ∑ a : Fin N, F (dI hM a) := by
  have hfil : (Finset.univ.filter fun i : Fin M => (i : ℕ) ∈ diagS N) = Finset.univ.image (dI hM) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, diagS, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, Fin.ext h⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  simp only [wv, mul_ite, mul_zero]
  rw [← Finset.sum_filter, hfil,
    Finset.sum_image (fun a _ b _ h => Fin.ext (pair_diag_inj (congrArg Fin.val h))), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- `Qw = w wᴴ` at the stage `M`. -/
def Qw (N M : ℕ) : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j => wv N i * star (wv N j)

theorem star_wv (i : ℕ) : star (wv N i) = wv N i := by
  unfold wv; split_ifs <;> simp [star_cN]

theorem wv_norm {M : ℕ} (hN : 1 ≤ N) (hM : N * N ≤ M) : ∑ k : Fin M, star (wv N k) * wv N k = 1 := by
  rw [sum_wv hM (fun k => star (wv N k))]
  have hd : ∀ a : Fin N, star (wv N (dI hM a)) = cN N := fun a => by
    rw [star_wv, wv, ite_eq_left (show ((dI hM a : Fin M) : ℕ) ∈ diagS N from
      Finset.mem_image.2 ⟨a, Finset.mem_range.2 a.2, rfl⟩)]
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm (cN N) (N : ℂ), mul_assoc, cN_sq hN]
  exact mul_inv_cancel₀ (by exact_mod_cast (by omega : N ≠ 0))

theorem Qw_mem {M : ℕ} (hN : 1 ≤ N) (hM : N * N ≤ M) : Qw N M ∈ Grass 1 M := by
  have hn := wv_norm hN hM
  have hidem : Qw N M * Qw N M = Qw N M := by
    ext i j
    simp only [Qw, Matrix.mul_apply, Matrix.of_apply]
    have : ∀ k : Fin M, wv N i * star (wv N k) * (wv N k * star (wv N j)) =
        wv N i * (star (wv N k) * wv N k) * star (wv N j) := fun k => by ring
    simp_rw [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hn, mul_one]
  refine ⟨isStarProjection_iff'.mpr ⟨hidem, ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose]
    ext i j
    simp [Qw, conjTranspose_apply, star_wv, mul_comm]
  · have h := rank_eq_trace hidem
    have ht : trace (Qw N M) = 1 := by
      rw [← hn]
      simp only [trace, diag, Qw, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [ht] at h
    exact_mod_cast h

/-! ### The trace against `Qw` -/

/-- A row sum of `A ⊗ Ā` against the diagonal. -/
def rowS (A : Grass 1 N) (i : ℕ) : ℂ :=
  ∑ c : Fin N, padG 1 N A (Nat.unpair i).1 c * starRingEnd ℂ (padG 1 N A (Nat.unpair i).2 c)

theorem trace_kron_Q {M : ℕ} (hN : 1 ≤ N) (hM : N * N ≤ M) (A : Grass 1 N) (G : Matrix (Fin M) (Fin M) ℂ)
    (hG : ∀ i j : Fin M, G i j = padG 1 N A (Nat.unpair i).1 (Nat.unpair j).1 *
      starRingEnd ℂ (padG 1 N A (Nat.unpair i).2 (Nat.unpair j).2)) :
    trace (G * Qw N M) = (N : ℂ)⁻¹ := by
  have hAA := A.2.1.isIdempotentElem.eq
  have hAh := herm_of_proj A.2.1
  have e1 : trace (G * Qw N M) = ∑ i : Fin M, (∑ j : Fin M, G i j * wv N j) * wv N i := by
    simp only [trace, diag, Matrix.mul_apply, Qw, Matrix.of_apply, star_wv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ i : Fin M, ∑ j : Fin M, G i j * wv N j = cN N * rowS A i := by
    intro i
    rw [sum_wv hM (G i), rowS]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hG]
    simp only [dI, Nat.unpair_pair]
  simp_rw [e2] at e1
  have e3 : ∑ i : Fin M, cN N * rowS A i * wv N i = cN N * ∑ a : Fin N, cN N * rowS A (dI hM a) :=
    sum_wv hM (fun i => cN N * rowS A i)
  rw [e1, e3, ← Finset.mul_sum, ← mul_assoc, cN_sq hN]
  have hsum : ∑ a : Fin N, rowS A (dI hM a) = 1 := by
    have ht := ProjectionFamilyClassifyingMap.trace_one A
    rw [← ht, ← hAA]
    simp only [trace, diag, Matrix.mul_apply, rowS, dI, Nat.unpair_pair, padG_fin]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have := congrFun (congrFun hAh c) a
    rw [conjTranspose_apply] at this
    rw [← this]; rfl
  rw [hsum, mul_one]

end ProjectionFamilyClassifyingMap

open ProjectionFamilyClassifyingMap

/-! ### Inverse lines -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem homotopic_const_of_rank {u v : MS} (h : u.1 = v.1) :
    (ContinuousMap.const X u).Homotopic (ContinuousMap.const X v) := by
  obtain ⟨γ⟩ := joined_sigma_of_fst h
  exact ⟨⟨⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

theorem rank_of_good {f : C(X, MS)} {N : ℕ} (h : Good f N) (x : X) : (matF f N x).rank = (f x).1 := by
  obtain ⟨Q, hQ⟩ := h x _ rfl
  rw [matF_eq hQ]; exact Q.2.2

/-- **Every line class has an inverse.** -/
theorem exists_inv_line {L : VectS X} (hL : IsLine L) : ∃ L', IsLine L' ∧ L * L' = 1 := by
  induction L using Quotient.inductionOn with | h f => ?_
  have hf : ∀ x, (f x).1 = 1 := hL
  by_cases hX : IsEmpty X
  · exact ⟨1, fun _ => rfl, by have := subsingleton_vectS (X := X); exact Subsingleton.elim _ _⟩
  rw [not_isEmpty_iff] at hX
  obtain ⟨x₀⟩ := hX
  obtain ⟨N, hN⟩ := exists_good f
  let p := famOf f N hN
  have hp1 : ∀ x, (p x).rank = 1 := fun x => (rank_of_good hN x).trans (hf x)
  have hN1 : 1 ≤ N := by
    have := rank_le_card_width (p x₀)
    rw [hp1, Fintype.card_fin] at this; exact this
  let pb := conjFam p
  refine ⟨⟦clsOf pb⟧, fun x => rank_conj (p.isStarProjection x) (hp1 x), ?_⟩
  let g := tensS f (clsOf pb)
  obtain ⟨M₀, hM₀⟩ := exists_good g
  let M := max M₀ (N * N)
  have hgM : Good g M := good_mono hM₀ (le_max_left _ _)
  have hNM : N * N ≤ M := le_max_right _ _
  let G := famOf g M hgM
  have hG1 : ∀ x, (G x).rank = 1 := fun x => by
    rw [famOf_apply, rank_of_good hgM]
    change (f x).1 * (pb x).rank = 1
    rw [hf, one_mul]
    exact rank_conj (p.isStarProjection x) (hp1 x)
  let Qf : ProjectionFamily X (Fin M) := ⟨fun _ => Qw N M, continuous_const, fun _ => (Qw_mem hN1 hNM).1⟩
  have hQ1 : ∀ x, (Qf x).rank = 1 := fun _ => (Qw_mem hN1 hNM).2
  have htr : ∀ x, trace (G x * Qf x) ≠ 0 := fun x => by
    have hfx : (f x).2.1 = padG 1 N ⟨p x, p.isStarProjection x, hp1 x⟩ := by
      obtain ⟨Q, hQ⟩ := hN x 1 (hf x)
      rw [hQ]; exact padG_congr _ _ (matF_eq hQ).symm
    have hpbx : (clsOf pb x).2.1 = fun i j => starRingEnd ℂ (padG 1 N ⟨p x, p.isStarProjection x, hp1 x⟩ i j) := by
      funext i j
      change padG _ N ⟨(p x).map (starRingEnd ℂ), conj_proj (p.isStarProjection x), rfl⟩ i j = _
      unfold padG
      split_ifs <;> simp
    have hGe : ∀ i j : Fin M, G x i j = padG 1 N ⟨p x, p.isStarProjection x, hp1 x⟩ (Nat.unpair i).1
        (Nat.unpair j).1 * starRingEnd ℂ (padG 1 N ⟨p x, p.isStarProjection x, hp1 x⟩ (Nat.unpair i).2
          (Nat.unpair j).2) := fun i j => by
      change (f x).2.1 (Nat.unpair i).1 (Nat.unpair j).1 * (clsOf pb x).2.1 (Nat.unpair i).2 (Nat.unpair j).2 = _
      rw [hfx, hpbx]
    rw [show Qf x = Qw N M from rfl, trace_kron_Q hN1 hNM _ _ hGe]
    exact inv_ne_zero (by exact_mod_cast (by omega : N ≠ 0))
  have h1 : (clsOf G).Homotopic (clsOf Qf) := clsOf_homotopic_rankOne hG1 hQ1 htr
  have h2 : (clsOf Qf).Homotopic (lineS : C(X, MS)) := by
    have e : clsOf Qf = ContinuousMap.const X (msOf ⟨Qw N M, (Qw_mem hN1 hNM).1⟩) := ContinuousMap.ext fun _ => rfl
    rw [e]
    exact homotopic_const_of_rank (hQ1 x₀)
  have hfp : clsOf p = f := clsOf_famOf f N hN
  have hgG : clsOf G = g := clsOf_famOf g M hgM
  change (⟦f⟧ : VectS X) * ⟦clsOf pb⟧ = ⟦lineS⟧
  rw [vmulS_mk]
  refine Quotient.sound ?_
  show (tensS f (clsOf pb)).Homotopic lineS
  have e : tensS f (clsOf pb) = clsOf G := hgG.symm
  rw [e]
  exact h1.trans h2

/-! ### The determinant as a unit -/

/-- **The determinant line as a unit of `VectS X`.** -/
def detU (v : VectS X) : (VectS X)ˣ :=
  Units.mkOfMulEqOne (detS v) (Classical.choose (exists_inv_line (isLine_detS v)))
    (Classical.choose_spec (exists_inv_line (isLine_detS v))).2

theorem detU_val (v : VectS X) : (detU v : VectS X) = detS v := rfl

/-- The determinant on actual classes, as an additive map to `Additive (VectS X)ˣ`. -/
def detHom : VectS X →+ Additive (VectS X)ˣ where
  toFun v := Additive.ofMul (detU v)
  map_zero' := by
    change Additive.ofMul (detU 0) = Additive.ofMul 1
    congr 1; exact Units.ext detS_zero
  map_add' u v := by
    change Additive.ofMul (detU (u + v)) = Additive.ofMul (detU u * detU v)
    congr 1; exact Units.ext (detS_add u v)

/-- **The determinant `K⁰(X) → Pic(X)`.** -/
def detK : KZeroS X →+ Additive (VectS X)ˣ := Algebra.GrothendieckAddGroup.lift detHom

theorem detK_of (v : VectS X) : detK (Algebra.GrothendieckAddGroup.of v) = Additive.ofMul (detU v) :=
  KRing.of_lift_apply _ v

open Hopf in
/-- **Reduction of the infinite order of `bott` to tensor powers of the Hopf line.** -/
theorem hopf_pow_eq_one_of_bott_torsion (k : ℕ) (h : k • bott = 0) :
    (⟦hopfLine⟧ : VectS (Grass 1 2)) ^ k = 1 := by
  have e := congrArg detK h
  rw [map_nsmul, map_zero, bott, map_sub, hK, detK_of, show (1 : KZeroS (Grass 1 2)) =
    Algebra.GrothendieckAddGroup.of vlineS from rfl, detK_of] at e
  have e2 : detU (vlineS : VectS (Grass 1 2)) = 1 := Units.ext (detS_line (L := vlineS) fun _ => rfl)
  rw [e2, ofMul_one, sub_zero, ← ofMul_pow] at e
  have e3 := congrArg (fun u => ((Additive.toMul u : (VectS (Grass 1 2))ˣ) : VectS (Grass 1 2))) e
  simp only [toMul_ofMul, toMul_zero, Units.val_pow_eq_pow_val, Units.val_one, detU_val] at e3
  rwa [detS_hopf] at e3

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
