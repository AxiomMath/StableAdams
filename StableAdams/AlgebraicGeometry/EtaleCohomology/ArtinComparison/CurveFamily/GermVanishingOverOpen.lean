module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.CoveringAtInfinity
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RetractVanishing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.GermVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberwiseDeformation
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.UniformRootBound
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R^{≥2} σ_* = 0` for classes over an open set of the base

The local form of germ vanishing needed for
Mayer–Vietoris arguments over the base: for an open `W ⊆ ℂ^m`, a point `v ∈ W` and a class `c` of degree `j + 2` on
`σ⁻¹(W)` (not necessarily the restriction of a global class), there is `δ > 0` with `B̄(v, δ) ⊆ W` and
`c|_{σ⁻¹(B̄(v, δ))} = 0`. The compact window is chosen inside `σ⁻¹(W)`.

* **`curveFam_germ_zero_open`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {n m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

lemma famBaseSet_mono (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) {C D : Set (Fin m → ℂ)} (h : C ⊆ D) :
    famBaseSet G C ⊆ famBaseSet G D := fun _ hx => h hx

/-- **The curve family has no higher direct images in degrees `≥ 2`: local form over an open base.** -/
theorem curveFam_germ_zero_open (k : Type) [Field k] (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) {H : MvPolynomial (Fin (m + 1)) ℂ}
    (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (coordMap G) {z | MvPolynomial.eval z H ≠ 0}) {W : Set (Fin m → ℂ)}
    (hW : IsOpen W) {v : Fin m → ℂ} (hvW : v ∈ W) (j : ℕ)
    (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (famBaseSet G W : Set (TopCat.of (AffPt A))))) (j + 2)) :
    ∃ (δ : ℝ) (hδ : Metric.closedBall v δ ⊆ W), 0 < δ ∧
      ConstCoh.Hmap k (TopCat.toSSet.map (inclAN (T := TopCat.of (AffPt A)) (famBaseSet_mono G hδ))) (j + 2) c = 0 := by
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.1 hW v hvW
  obtain ⟨ε, hε, hεε₀⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ := ⟨ε₀ / 2, by positivity, by linarith⟩
  obtain ⟨R₀, hR₀, hWin⟩ := famWin_germ_zero k q hq S hS lift hlift G hG v
  obtain ⟨R₁, hR₁, hb⟩ := exists_uniform_root_bound H hH (isCompact_closedBall v ε)
  obtain ⟨R, hRR₀, hRR₁⟩ : ∃ R, R₀ ≤ R ∧ R₁ ≤ R := ⟨max R₀ R₁, le_max_left _ _, le_max_right _ _⟩
  have hR : 0 < R := hR₀.trans_le hRR₀
  let K : Set (TopCat.of (AffPt A)) := affSemiWin q (famQ lift G v R ε)
  -- the window lies over `W`
  have hKW : K ⊆ famBaseSet G W := fun x hx => by
    have hx' := (mem_affSemiWin_famQ q lift hlift G v hR.le x).1 hx
    have hd : dist (fun i => x (G (X i.succ))) v ≤ ε := by
      refine (dist_pi_le_iff hε.le).2 fun i => ?_
      rw [Complex.dist_eq]
      have := Finset.single_le_sum (f := fun i => ‖x (G (X i.succ)) - v i‖ ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
      exact (sq_le_sq₀ (norm_nonneg _) hε.le).1 (this.trans hx'.2)
    have hmem : (fun i => x (G (X i.succ))) ∈ W := hball₀ (Metric.mem_ball.2 (lt_of_le_of_lt hd hεε₀))
    exact hmem
  let ιK : TopCat.of K ⟶ TopCat.of (famBaseSet G W : Set (TopCat.of (AffPt A))) := inclAN hKW
  obtain ⟨V, hV, hvV, hV0⟩ := hWin R hRR₀ ε hε.le j (ConstCoh.Hmap k (TopCat.toSSet.map ιK) (j + 2) c)
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hV v hvV
  obtain ⟨δ, hδ, hδε', hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε' ∧ δ ≤ ε / (m + 1) :=
    ⟨min (ε' / 2) (ε / (m + 1)), lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have hεm : ε / ((m : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let C' := Metric.closedBall v δ
  have hC'ε : C' ⊆ Metric.closedBall v ε := Metric.closedBall_subset_closedBall (hδ1.trans hεm)
  have hC'W : C' ⊆ W := fun w hw => hball₀ (Metric.mem_ball.2 (lt_of_le_of_lt (hC'ε hw) hεε₀))
  refine ⟨δ, hC'W, hδ, ?_⟩
  have hcov' := isCoveringMap_famProj_curve (C := C') hcov
    (R := R) (fun z hz hzC => hb z (hRR₁.trans hz) (hC'ε hzC))
  refine famDisc_restrict_zero hcov' k (continuous_famP G C') (continuous_famS G C') hR _ ?_
  let Z : Set (TopCat.of (famBaseSet G C')) := {x | ‖famP G C' x‖ ≤ R}
  let PV : Set (TopCat.of K) := (fun x : TopCat.of K => tupleEval (fun i => G (X i.succ)) x.1) ⁻¹' V
  have hmemK : ∀ z : Z, (z.1.1 : AffPt A) ∈ K := fun z => by
    show z.1.1 ∈ affSemiWin q (famQ lift G v R ε)
    rw [mem_affSemiWin_famQ q lift hlift G v hR.le]
    refine ⟨z.2, ?_⟩
    have hz : dist (fun i => z.1.1 (G (X i.succ))) v ≤ δ := Metric.mem_closedBall.1 z.1.2
    have hi : ∀ i, ‖z.1.1 (G (X i.succ)) - v i‖ ^ 2 ≤ δ ^ 2 := fun i => by
      have : dist (z.1.1 (G (X i.succ))) (v i) ≤ δ := (dist_pi_le_iff hδ.le).1 hz i
      rw [Complex.dist_eq] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    calc ∑ i, ‖z.1.1 (G (X i.succ)) - v i‖ ^ 2 ≤ ∑ _i : Fin m, δ ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = m * δ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ m * (ε / (m + 1)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδ1 2) (Nat.cast_nonneg m)
      _ ≤ ε ^ 2 := by
          rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith [sq_nonneg ε, sq_nonneg (m : ℝ)]
  have hmemV : ∀ z : Z, (⟨z.1.1, hmemK z⟩ : TopCat.of K) ∈ PV := fun z => by
    have hz : dist (tupleEval (fun i => G (X i.succ)) z.1.1) v ≤ δ := Metric.mem_closedBall.1 z.1.2
    have h2 : tupleEval (fun i => G (X i.succ)) z.1.1 ∈ V :=
      hball (Metric.mem_ball.2 (lt_of_le_of_lt hz hδε'))
    exact h2
  let β : TopCat.of Z ⟶ TopCat.of PV := TopCat.ofHom ⟨fun z => ⟨⟨z.1.1, hmemK z⟩, hmemV z⟩, by fun_prop⟩
  have key : ConstCoh.Hmap k (TopCat.toSSet.map (β ≫ inclU PV ≫ ιK)) (j + 2) c = 0 := by
    rw [Functor.map_comp, Functor.map_comp, ConstCoh.Hmap_comp_apply, ConstCoh.Hmap_comp_apply, hV0, map_zero]
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp]
  exact key

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
