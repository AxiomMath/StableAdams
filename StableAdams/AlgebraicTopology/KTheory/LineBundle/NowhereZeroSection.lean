module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.ToProjectionFamily
public import StableAdams.AlgebraicTopology.KTheory.LineBundle.IsLine
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneIsoOfHomotopy
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneHomotopy
import StableAdams.AlgebraicTopology.KTheory.LineBundle.Invertible
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivial lines are exactly the lines with a nowhere-zero section; lines on contractible spaces are trivial

For a classifying map `f : C(X, MS)` of rank one everywhere:

* **`exists_section`** (`X` compact metric): if `⟦f⟧ = 1` then at some good stage `M` there is a continuous
  `s : X → ℂᴹ`, nowhere zero, with `f(x) s(x) = s(x)` (`iso_of_rankOne_path` along a homotopy to the trivial
  line);
* **`eq_one_of_section`** (`X` compact): conversely a continuous nowhere-zero section of the projection family of
  `f` at a good stage gives `⟦f⟧ = 1` (the partial isometry `ℂ → range f(x)`, `1 ↦ s/|s|`, and `vectS_eq_of_iso`); `proj_eq_vecMulVec`: a rank-one projection fixing a unit vector `v` is `v vᴴ`;
* **`line_eq_one_of_contractible`**: on a compact contractible space every line class is `1`.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

open ProjectionFamilyClassifyingMap

/-! ### From triviality to a section -/

theorem exists_section {X : Type} [MetricSpace X] [CompactSpace X] {f : C(X, MS)} (hf1 : ∀ x, (f x).1 = 1)
    (h : (⟦f⟧ : VectS X) = 1) :
    ∃ (M : ℕ) (_ : Good f M) (s : X → Fin M → ℂ), Continuous s ∧ ∀ x, matF f M x *ᵥ s x = s x ∧ s x ≠ 0 := by
  obtain ⟨H⟩ := Quotient.exact (show (⟦f⟧ : VectS X) = ⟦lineS⟧ from h)
  obtain ⟨M₀, hM₀⟩ := exists_good (homR H)
  let M := max M₀ 1
  have hM : Good (homR H) M := good_mono hM₀ (le_max_left _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  let F := famOf (homR H) M hM
  have hrank : ∀ z, (homR H z).1 = 1 := by
    rintro ⟨P, t⟩
    have hc : Continuous fun s : I => (H (s, P)).1 :=
      continuous_rankMS (H.toContinuousMap.comp ⟨fun s => (s, P), by fun_prop⟩)
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) hc (x := t) (y := 0)
    change (H (t, P)).1 = 1
    rw [this, H.apply_zero, hf1]
  have hFr : ∀ z, (F z).rank = 1 := fun z => (rank_of_good hM z).trans (hrank z)
  obtain ⟨e⟩ := iso_of_rankOne_path F hFr
  have hs0 : ∀ P, (sliceF F 0) P = matF f M P := fun P => matF_homR_zero H M P
  have hs1 : ∀ P, (sliceF F 1) P = matF lineS M P := fun P => matF_homR_one H M P
  let e₀ : Fin M → ℂ := Pi.single ⟨0, hM1⟩ 1
  let s : X → Fin M → ℂ := fun P => (e.hom P)ᴴ *ᵥ e₀
  have hE : ∀ P, (sliceF F 1) P *ᵥ e₀ = e₀ := fun P => by
    rw [hs1]
    funext i
    simp only [mulVec, dotProduct, matF, Matrix.of_apply, e₀, Pi.single_apply]
    rw [Finset.sum_eq_single ⟨0, hM1⟩ (fun j _ hj => by simp [hj]) (by simp)]
    change lineS.toFun P |>.2.1 i 0 * 1 = _
    simp only [lineS, ContinuousMap.const_apply, ContinuousMap.toFun_eq_coe, mul_one]
    rw [trivPlane_one_val']
    by_cases hi : (i : ℕ) = 0
    · have : i = ⟨0, hM1⟩ := Fin.ext hi
      simp [this]
    · have : i ≠ ⟨0, hM1⟩ := fun h' => hi (by rw [h'])
      simp [hi, this]
  refine ⟨M, good_homotopy H hM |>.1, s, (e.continuous_hom.matrix_conjTranspose).matrix_mulVec continuous_const,
    fun P => ⟨?_, ?_⟩⟩
  · rw [← hs0]
    change (sliceF F 0) P *ᵥ ((e.hom P)ᴴ *ᵥ e₀) = (e.hom P)ᴴ *ᵥ e₀
    rw [← e.adjoint_mul P, mulVec_mulVec, Matrix.mul_assoc, e.mul_adjoint P, ← mulVec_mulVec, hE]
  · intro h0
    have h1 : e.hom P *ᵥ s P = e₀ := by
      change e.hom P *ᵥ ((e.hom P)ᴴ *ᵥ e₀) = e₀
      rw [mulVec_mulVec, e.mul_adjoint P, hE]
    rw [h0, mulVec_zero] at h1
    have := congrFun h1 ⟨0, hM1⟩
    simp [e₀] at this

/-! ### From a section to triviality -/

theorem proj_eq_vecMulVec {M : ℕ} (P : Grass 1 M) {v : Fin M → ℂ} (hv : star v ⬝ᵥ v = 1) (hPv : P.1 *ᵥ v = v) :
    vecMulVec v (star v) = P.1 := by
  have hPh := herm_of_proj P.2.1
  have hvP : vecMulVec v (star v) = P.1 * vecMulVec v (star v) * P.1 := by
    rw [Matrix.mul_vecMulVec, hPv, Matrix.vecMulVec_mul,
      show star v ᵥ* P.1 = star v ᵥ* (P.1)ᴴ by rw [hPh], ← star_mulVec, hPv]
  have ht : trace (P.1 * vecMulVec v (star v)) = 1 := by
    rw [Matrix.mul_vecMulVec, hPv, trace_vecMulVec, dotProduct_comm, hv]
  rw [hvP, sandwich, ht, one_smul]

theorem eq_one_of_section {X : Type} [TopologicalSpace X] [CompactSpace X] {f : C(X, MS)}
    (hf1 : ∀ x, (f x).1 = 1) {M : ℕ} (hM : Good f M) (s : X → Fin M → ℂ) (hs : Continuous s)
    (hfix : ∀ x, matF f M x *ᵥ s x = s x) (hne : ∀ x, s x ≠ 0) : (⟦f⟧ : VectS X) = 1 := by
  let r : X → ℝ := fun x => ∑ i, Complex.normSq (s x i)
  have hrpos : ∀ x, 0 < r x := fun x => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hne x)
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (Finset.single_le_sum (f := fun i => Complex.normSq (s x i)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i))
  have hrc : Continuous r := continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp ((continuous_apply i).comp hs)
  let c : X → ℂ := fun x => (((Real.sqrt (r x))⁻¹ : ℝ) : ℂ)
  have hcc : Continuous c := Complex.continuous_ofReal.comp
    ((Real.continuous_sqrt.comp hrc).inv₀ fun x => (Real.sqrt_pos.2 (hrpos x)).ne')
  let v : X → Fin M → ℂ := fun x => c x • s x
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
  have hvfix : ∀ x, matF f M x *ᵥ v x = v x := fun x => by
    simp only [v, mulVec_smul, hfix]
  let p := famOf f M hM
  let T : ProjectionFamily X (Fin 1) := ⟨fun _ => 1, continuous_const, fun _ => IsStarProjection.one _⟩
  let e : ProjectionIso T p :=
    { hom := fun x => Matrix.of fun i _ => v x i
      continuous_hom := continuous_matrix fun i _ => (continuous_apply i).comp (hcc.smul hs)
      adjoint_mul := fun x => by
        ext a b
        fin_cases a; fin_cases b
        have := hv1 x
        simp only [dotProduct, Pi.star_apply] at this
        change ((Matrix.of fun i (_ : Fin 1) => v x i)ᴴ * Matrix.of fun i _ => v x i) 0 0 =
          (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
        exact this
      mul_adjoint := fun x => by
        have hP : matF f M x ∈ Grass 1 M := by
          obtain ⟨Q, hQ⟩ := hM x 1 (hf1 x)
          rw [matF_eq hQ]; exact Q.2
        have := proj_eq_vecMulVec ⟨matF f M x, hP⟩ (hv1 x) (hvfix x)
        rw [famOf_apply]
        refine Eq.trans ?_ this
        ext i j
        simp [Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply] }
  have h1 := vectS_eq_of_iso e
  rw [clsOf_famOf] at h1
  rw [← h1]
  refine congrArg (Quotient.mk _) (ContinuousMap.ext fun x => ?_)
  change msOf ⟨(1 : Matrix (Fin 1) (Fin 1) ℂ), _⟩ = ⟨1, lineG⟩
  refine sig_val_eq (Matrix.rank_one.trans (Fintype.card_fin 1)) ?_
  funext i j
  rw [trivPlane_one_val']
  rcases Nat.lt_or_ge i 1 with hi | hi <;> rcases Nat.lt_or_ge j 1 with hj | hj
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp [padG]
  · simp [padG, hi, show ¬ j < 1 by omega, show j ≠ 0 by omega]
  · simp [padG, show ¬ i < 1 by omega, show i ≠ 0 by omega]
  · simp [padG, show ¬ i < 1 by omega, show i ≠ 0 by omega]

/-! ### Contractible spaces -/

/-- **Every line class on a compact contractible space is trivial.** -/
theorem line_eq_one_of_contractible {X : Type} [TopologicalSpace X] [CompactSpace X] [ContractibleSpace X]
    {L : VectS X} (hL : IsLine L) : L = 1 := by
  induction L using Quotient.inductionOn with | h f => ?_
  obtain ⟨p, hp⟩ := id_nullhomotopic X
  have h1 : f.Homotopic (ContinuousMap.const X (f p)) := by
    have := (ContinuousMap.Homotopic.refl f).comp hp
    simpa using this
  have h2 := homotopic_const_of_rank (X := X) (u := f p) (v := ⟨1, lineG⟩) (hL p)
  exact Quotient.sound (h1.trans h2)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
