module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.GermVanishingOverOpen
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.GermVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberwiseDeformation
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ProperBaseChange
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.UniformRootBound
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stalks of the curve-family direct image inject into fibre cohomology

The injectivity half of proper base change for the (non-proper)
curve family `σ = curveSigma G` of a finite projection in Noether position: for every degree `n`, every open `W` of
the base, `v ∈ W` and every class `c` on `σ⁻¹(W)` vanishing on the full fibre `σ⁻¹{v}`, there is `δ > 0` with
`c|_{σ⁻¹(B̄(v, δ))} = 0` (proper base change in the compact window, the uniform branch bound, the deformation retraction).
Consequently a germ at `v` of the direct image presheaf whose representing section restricts to zero on the
fibre `H^n(σ⁻¹{v})` is zero: the stalk injects into fibre cohomology.

* **`curveFam_fibre_zero`**;
* **`germ_eq_zero_of_fibre`**: germs are detected by restriction to the fibre.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set MvPolynomial StableAdams.EtaleHomotopyType Limits

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {nq m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- **A class vanishing on a full fibre of the curve family vanishes over a neighbourhood of the base point.** -/
theorem curveFam_fibre_zero (k : Type) [Field k] (q : MvPolynomial (Fin nq) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin nq) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin nq) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin nq) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hcov : IsCoveringMapOn (AffPt.coordMap G) {z | MvPolynomial.eval z H ≠ 0}) {W : Set (Fin m → ℂ)}
    (hW : IsOpen W) {v : Fin m → ℂ} (hvW : v ∈ W) {nn : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (famBaseSet G W : Set (TopCat.of (AffPt A))))) nn)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclAN (T := TopCat.of (AffPt A))
      (famBaseSet_mono G (singleton_subset_iff.2 hvW)))) nn c = 0) :
    ∃ (δ : ℝ) (hδ : Metric.closedBall v δ ⊆ W), 0 < δ ∧
      ConstCoh.Hmap k (TopCat.toSSet.map (inclAN (T := TopCat.of (AffPt A)) (famBaseSet_mono G hδ))) nn c = 0 := by
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.1 hW v hvW
  obtain ⟨ε, hε, hεε₀⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ := ⟨ε₀ / 2, by positivity, by linarith⟩
  obtain ⟨R, hR, hb⟩ := exists_uniform_root_bound H hH (isCompact_closedBall v ε)
  let K : Set (TopCat.of (AffPt A)) := affSemiWin q (famQ lift G v R ε)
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
  let t : Fin m → A := fun i => G (X i.succ)
  -- the class vanishes on the fibre inside the window
  let FK : Set (TopCat.of K) := {x | x.1 ∈ cpxZero (fibreT t v)}
  have hFK : ∀ x : FK, (x.1.1 : TopCat.of (AffPt A)) ∈ famBaseSet G ({v} : Set (Fin m → ℂ)) := fun x => by
    have h1 : tupleEval t x.1.1 = v := (mem_cpxZero_fibreT t v x.1.1).1 x.2
    exact h1
  let γ : TopCat.of FK ⟶ TopCat.of (famBaseSet G ({v} : Set (Fin m → ℂ)) : Set (TopCat.of (AffPt A))) :=
    TopCat.ofHom ⟨fun x => ⟨x.1.1, hFK x⟩, by fun_prop⟩
  have hcK : ConstCoh.Hmap k (TopCat.toSSet.map (inclU FK)) nn
      (ConstCoh.Hmap k (TopCat.toSSet.map ιK) nn c) = 0 := by
    have key : ConstCoh.Hmap k (TopCat.toSSet.map
        (γ ≫ inclAN (T := TopCat.of (AffPt A)) (famBaseSet_mono G (singleton_subset_iff.2 hvW)))) nn c = 0 := by
      rw [Functor.map_comp, ConstCoh.Hmap_comp_apply, hc, map_zero]
    rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp]
    exact key
  have hbd := isBounded_famQ q hq S hS lift hlift G hG v hR.le hε.le
  obtain ⟨V, hV, hvV, hV0⟩ := semi_fibre_zero k q hq S hS lift hlift _ hbd t v _ hcK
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
    (R := R) (fun z hz hzC => hb z hz (hC'ε hzC))
  refine famDisc_restrict_zero hcov' k (continuous_famP G C') (continuous_famS G C') hR _ ?_
  let Z : Set (TopCat.of (famBaseSet G C')) := {x | ‖famP G C' x‖ ≤ R}
  let PV : Set (TopCat.of K) := (fun x : TopCat.of K => tupleEval t x.1) ⁻¹' V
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
    have hz : dist (tupleEval t z.1.1) v ≤ δ := Metric.mem_closedBall.1 z.1.2
    have h2 : tupleEval t z.1.1 ∈ V := hball (Metric.mem_ball.2 (lt_of_le_of_lt hz hδε'))
    exact h2
  let β : TopCat.of Z ⟶ TopCat.of PV := TopCat.ofHom ⟨fun z => ⟨⟨z.1.1, hmemK z⟩, hmemV z⟩, by fun_prop⟩
  have key : ConstCoh.Hmap k (TopCat.toSSet.map (β ≫ inclU PV ≫ ιK)) nn c = 0 := by
    rw [Functor.map_comp, Functor.map_comp, ConstCoh.Hmap_comp_apply, ConstCoh.Hmap_comp_apply, hV0, map_zero]
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp]
  exact key

/-- **Germs of the curve-family direct image are detected on the fibre**: a section over `U ∋ v` vanishing on the
full fibre `σ⁻¹{v}` has zero germ at `v`. -/
theorem germ_eq_zero_of_fibre (k : Type) [Field k] (q : MvPolynomial (Fin nq) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin nq) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin nq) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin nq) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hcov : IsCoveringMapOn (AffPt.coordMap G) {z | MvPolynomial.eval z H ≠ 0}) (n : ℕ) (v : Fin m → ℂ)
    (U : Opens (TopCat.of (Fin m → ℂ))) (hvU : v ∈ U) (s : (dirImPre (curveSigma G) k n).obj (op U))
    (hs : ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G) (singleton_subset_iff.2 hvU))) n s = 0) :
    (dirImPre (curveSigma G) k n).germ U v hvU s = 0 := by
  obtain ⟨δ, hδ, hδ0, h0⟩ := curveFam_fibre_zero k q hq S hS lift hlift G hH hG hcov U.2 hvU (nn := n) s hs
  let U' : Opens (TopCat.of (Fin m → ℂ)) := ⟨Metric.ball v δ, Metric.isOpen_ball⟩
  have hU' : U' ≤ U := fun w hw => hδ (Metric.ball_subset_closedBall hw)
  have hvU' : v ∈ U' := Metric.mem_ball_self hδ0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hU') v hvU']
  have hb : (Metric.ball v δ : Set (Fin m → ℂ)) ⊆ Metric.closedBall v δ := Metric.ball_subset_closedBall
  have hres : ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G) (homOfLE hU').le)) n s = 0 := by
    have heq : dirIncl (curveSigma G) (homOfLE hU').le =
        dirIncl (curveSigma G) hb ≫ inclAN (T := TopCat.of (AffPt A)) (famBaseSet_mono G hδ) := rfl
    rw [heq]
    erw [Functor.map_comp, ConstCoh.Hmap_comp_apply, h0, map_zero]
  have hres' : ((dirImPre (curveSigma G) k n).map (homOfLE hU').op) s = 0 := hres
  rw [hres', map_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
