module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.GermVanishingOverOpen
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.GermVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberwiseDeformation
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberRestrictionSection
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.UniformRootBound
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every class on a full fibre of the curve family extends over a base neighbourhood

The surjectivity half of proper base change for the (non-proper)
curve family `σ` of a finite projection in Noether position: for every base point `v` and every
class `e` on the full fibre `σ⁻¹{v}`, there are `δ > 0` and a class on `σ⁻¹(B̄(v, δ))` restricting to `e`. With the injectivity half (`curveFam_fibre_zero`)
this identifies the stalks of the direct image presheaf with the fibre cohomology `H^n(σ⁻¹{v})`.

The fibre deformation retracts onto its disc window (over the base `{v}`); a class there extends linearly
over a base neighbourhood inside the compact window (`semi_fibre_section`); over a small closed ball the family
deformation retracts onto its windowed part, so the class lifts; injectivity of restriction to the fibre
window identifies the restriction to the fibre with `e`.

* **`curveFam_fibre_extend`**.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {nq m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

set_option maxHeartbeats 1600000 in
/-- **Classes on a full fibre extend over a base neighbourhood.** -/
theorem curveFam_fibre_extend (k : Type) [Field k] (q : MvPolynomial (Fin nq) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin nq) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin nq) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin nq) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hcov : IsCoveringMapOn (AffPt.coordMap G) {z | MvPolynomial.eval z H ≠ 0}) (v : Fin m → ℂ) {nn : ℕ}
    (e : ConstCoh.H k (TopCat.toSSet.obj
      (TopCat.of (famBaseSet G ({v} : Set (Fin m → ℂ)) : Set (TopCat.of (AffPt A))))) nn) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (ê : ConstCoh.H k (TopCat.toSSet.obj
        (TopCat.of (famBaseSet G (Metric.closedBall v δ) : Set (TopCat.of (AffPt A))))) nn),
      ConstCoh.Hmap k (TopCat.toSSet.map (inclAN (T := TopCat.of (AffPt A))
        (famBaseSet_mono G (singleton_subset_iff.2 (Metric.mem_closedBall_self hδ.le))))) nn ê = e := by
  -- the radius and the window
  obtain ⟨R, hR, hb⟩ := exists_uniform_root_bound H hH (isCompact_closedBall v 1)
  let ε : ℝ := 1
  have hε : (0 : ℝ) < ε := one_pos
  let t : Fin m → A := fun i => G (X i.succ)
  let Q := famQ lift G v R ε
  let K : Set (TopCat.of (AffPt A)) := affSemiWin q Q
  have hbd := isBounded_famQ q hq S hS lift hlift G hG v hR.le hε.le
  -- the fibre and its disc window
  let Ev := famBaseSet G ({v} : Set (Fin m → ℂ))
  have hvball : ({v} : Set (Fin m → ℂ)) ⊆ Metric.closedBall v 1 :=
    singleton_subset_iff.2 (Metric.mem_closedBall_self zero_le_one)
  have hcovv := isCoveringMap_famProj_curve (C := ({v} : Set (Fin m → ℂ))) hcov (R := R)
    (fun z hz hzC => hb z hz (hvball hzC))
  let Zv : Set (TopCat.of Ev) := {x | ‖famP G {v} x‖ ≤ R}
  have hσv : ∀ x : TopCat.of Ev, (fun i => x.1 (G (X i.succ))) = v := fun x => x.2
  have hmemKv : ∀ x : Zv, (x.1.1 : AffPt A) ∈ K := fun x => by
    show x.1.1 ∈ affSemiWin q (famQ lift G v R ε)
    rw [mem_affSemiWin_famQ q lift hlift G v hR.le]
    refine ⟨x.2, ?_⟩
    have h0 : ∀ i, x.1.1 (G (X i.succ)) - v i = 0 := fun i => by
      rw [← hσv x.1]; exact sub_self _
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  let FK := fibreSetW q Q t v
  have hmemFK : ∀ x : Zv, (⟨x.1.1, hmemKv x⟩ : TopCat.of K) ∈ FK := fun x =>
    (mem_cpxZero_fibreT t v x.1.1).2 (hσv x.1)
  let φ : TopCat.of Zv ⟶ TopCat.of FK := TopCat.ofHom ⟨fun x => ⟨⟨x.1.1, hmemKv x⟩, hmemFK x⟩, by fun_prop⟩
  let φi : TopCat.of FK ⟶ TopCat.of Zv := TopCat.ofHom ⟨fun y => ⟨⟨y.1.1, (mem_cpxZero_fibreT t v y.1.1).1 y.2⟩,
    ((mem_affSemiWin_famQ q lift hlift G v hR.le y.1.1).1 y.1.2).1⟩, by fun_prop⟩
  have hφφi : φ ≫ φi = 𝟙 _ := rfl
  -- the linear section over a base neighbourhood
  obtain ⟨V, hV, hvV, h, sp, hsp⟩ := semi_fibre_section k q hq S hS lift hlift Q hbd t v nn
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hV v hvV
  obtain ⟨δ, hδ, hδε', hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε' ∧ δ ≤ ε / (m + 1) :=
    ⟨min (ε' / 2) (ε / (m + 1)), lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have hεm : ε / ((m : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let C' := Metric.closedBall v δ
  have hC'1 : C' ⊆ Metric.closedBall v 1 := Metric.closedBall_subset_closedBall (hδ1.trans hεm)
  have hcov' := isCoveringMap_famProj_curve (C := C') hcov (R := R) (fun z hz hzC => hb z hz (hC'1 hzC))
  let E' := famBaseSet G C'
  let Z' : Set (TopCat.of E') := {x | ‖famP G C' x‖ ≤ R}
  let PV : Set (TopCat.of K) := (fun x : TopCat.of K => tupleEval t x.1) ⁻¹' V
  have hmemK : ∀ z : Z', (z.1.1 : AffPt A) ∈ K := fun z => by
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
  have hmemV : ∀ z : Z', (⟨z.1.1, hmemK z⟩ : TopCat.of K) ∈ PV := fun z => by
    have hz : dist (tupleEval t z.1.1) v ≤ δ := Metric.mem_closedBall.1 z.1.2
    have h2 : tupleEval t z.1.1 ∈ V := hball (Metric.mem_ball.2 (lt_of_le_of_lt hz hδε'))
    exact h2
  let β : TopCat.of Z' ⟶ TopCat.of PV := TopCat.ofHom ⟨fun z => ⟨⟨z.1.1, hmemK z⟩, hmemV z⟩, by fun_prop⟩
  have hvC' : v ∈ C' := Metric.mem_closedBall_self hδ.le
  have hEvE' : (Ev : Set (TopCat.of (AffPt A))) ⊆ E' := famBaseSet_mono G (singleton_subset_iff.2 hvC')
  let ζ : TopCat.of Zv ⟶ TopCat.of Z' := TopCat.ofHom ⟨fun x => ⟨⟨x.1.1, hEvE' x.1.2⟩, x.2⟩, by fun_prop⟩
  -- construct the extension
  let eZ := ConstCoh.Hmap k (TopCat.toSSet.map (inclU Zv)) nn e
  let eF := ConstCoh.Hmap k (TopCat.toSSet.map φi) nn eZ
  let e2 := ConstCoh.Hmap k (TopCat.toSSet.map β) nn (sp eF)
  obtain ⟨ê, hê⟩ := restrict_surj_famDisc hcov' k (continuous_famP G C') (continuous_famS G C') hR nn e2
  refine ⟨δ, hδ, ê, ?_⟩
  -- injectivity of restriction to the fibre window
  have hinj : ∀ a b : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of Ev)) nn,
      ConstCoh.Hmap k (TopCat.toSSet.map (inclU Zv)) nn a =
        ConstCoh.Hmap k (TopCat.toSSet.map (inclU Zv)) nn b → a = b := fun a b hab => by
    have := famDisc_restrict_zero hcovv k (continuous_famP G {v}) (continuous_famS G {v}) hR (a - b)
      (by rw [map_sub, hab, sub_self])
    exact sub_eq_zero.1 this
  apply hinj
  have hFsp : ConstCoh.Hmap k (TopCat.toSSet.map (inclAN h)) nn (sp eF) = eF := by
    have := congrArg (fun f => f eF) hsp
    simpa using this
  have hlast : ConstCoh.Hmap k (TopCat.toSSet.map φ) nn eF = eZ := by
    show ConstCoh.Hmap k (TopCat.toSSet.map φ) nn (ConstCoh.Hmap k (TopCat.toSSet.map φi) nn eZ) = eZ
    rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, hφφi, CategoryTheory.Functor.map_id, ConstCoh.Hmap_id]
    rfl
  have key2 : ConstCoh.Hmap k (TopCat.toSSet.map (φ ≫ inclAN h)) nn (sp eF) = eZ := by
    rw [Functor.map_comp, ConstCoh.Hmap_comp_apply, hFsp, hlast]
  have key1 : ConstCoh.Hmap k (TopCat.toSSet.map ζ) nn e2 = eZ := by
    show ConstCoh.Hmap k (TopCat.toSSet.map ζ) nn (ConstCoh.Hmap k (TopCat.toSSet.map β) nn (sp eF)) = eZ
    rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp]
    exact key2
  have key : ConstCoh.Hmap k (TopCat.toSSet.map (ζ ≫ inclU Z')) nn ê = eZ := by
    rw [Functor.map_comp, ConstCoh.Hmap_comp_apply, hê, key1]
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp]
  exact key

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
