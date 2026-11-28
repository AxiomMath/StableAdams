module

public import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermTensorIdempotent
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.Analysis.Complex.Germ.AtOrigin
import StableAdams.RingTheory.Etale.FiberCount.GenericEtaleDomain
import StableAdams.RingTheory.Etale.FiberCount.GenericCount
import StableAdams.RingTheory.Etale.FiberCount.NormalBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sheet data of a Noether normalization

Let `B` be an integrally closed domain of finite type over `ℂ`, `g : P = ℂ[x₁, …, xₙ] → B` finite
and injective, and `h ∈ B` nonzero. `exists_sheet_data` produces `c ∈ B` (primitive, with
minimal polynomial `μ` over `P`) and a nonzero `D ∈ P` with the following properties. Write
`p y = μ(y, T)` and `Z = {D = 0}`.

* every point `z` satisfies `p (π z) (c z) = 0`, where `π = coordPt g`;
* for `y ∉ Z`: `p y` is separable, the points over `y` are exactly the roots of `p y` (via `c`), and
  `c` is injective on the fibre;
* `h z = 0` implies `π z ∈ Z`;
* `(y, T) ↦ p y (T)` is analytic.
-/

noncomputable section

open Filter Topology Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

attribute [local instance] FractionRing.liftAlgebra

variable {n : ℕ} {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [IsIntegrallyClosed B]
  [Algebra.FiniteType ℂ B]

/-- The fibrewise polynomial of a polynomial over `P`. -/
def fibPoly (μ : (MvPolynomial (Fin n) ℂ)[X]) (y : Fin n → ℂ) : ℂ[X] := μ.map (MvPolynomial.eval y)

lemma fibPoly_eval_analytic (μ : (MvPolynomial (Fin n) ℂ)[X]) (q : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ => (fibPoly μ q.1).eval q.2) q := by
  have : (fun q : (Fin n → ℂ) × ℂ => (fibPoly μ q.1).eval q.2) =
      fun q => ∑ k ∈ Finset.range (μ.natDegree + 1), MvPolynomial.eval q.1 (μ.coeff k) * q.2 ^ k := by
    funext q
    rw [fibPoly, eval_map, eval₂_eq_sum_range]
  rw [this]
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  refine AnalyticAt.mul ?_ (analyticAt_snd.pow k)
  have h1 : AnalyticAt ℂ (fun y : Fin n → ℂ => MvPolynomial.eval (0 + y) (μ.coeff k)) q.1 :=
    analyticAt_mvPolynomial_eval _ 0 q.1
  simp only [zero_add] at h1
  exact h1.comp analyticAt_fst

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **The sheet data of a Noether normalization.** -/
theorem exists_sheet_data (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (hg : Function.Injective g)
    (hgf : g.toRingHom.Finite) {h : B} (hh : h ≠ 0) :
    ∃ (c : B) (μ : (MvPolynomial (Fin n) ℂ)[X]) (D : MvPolynomial (Fin n) ℂ),
      μ.Monic ∧ D ≠ 0 ∧ (μ.map g.toRingHom).eval c = 0 ∧
      (∀ z : AffPt B, (fibPoly μ (coordPt g z)).IsRoot (z c)) ∧
      (∀ y, MvPolynomial.eval y D ≠ 0 → (fibPoly μ y).Separable) ∧
      (∀ y, MvPolynomial.eval y D ≠ 0 → ∀ t,
        (fibPoly μ y).IsRoot t ↔ ∃ z : AffPt B, coordPt g z = y ∧ z c = t) ∧
      (∀ y, MvPolynomial.eval y D ≠ 0 →
        Set.InjOn (fun z : AffPt B => z c) (coordPt g ⁻¹' {y})) ∧
      (∀ z : AffPt B, z h = 0 → MvPolynomial.eval (coordPt g z) D = 0) := by
  classical
  set P := MvPolynomial (Fin n) ℂ
  letI : Algebra P B := g.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ P B := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  haveI : Module.Finite P B := hgf
  haveI : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).2 hg
  obtain ⟨c, hdeg⟩ := Artin.exists_primitive (A := P) (C := B)
  set μ := minpoly P c
  have hcint : IsIntegral P c := Algebra.IsIntegral.isIntegral c
  have hμ : μ.Monic := minpoly.monic hcint
  have hpos : 0 < Module.finrank (FractionRing P) (FractionRing B) := Module.finrank_pos
  obtain ⟨pp, qq, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant μ (derivative μ) le_rfl le_rfl
    (Or.inl (by omega))
  set r := μ.resultant (derivative μ)
  have hr : r ≠ 0 := Artin.resultant_ne_zero_of_primitive c
  have hb := Artin.exists_aeval_eq_pow_mul c hdeg hpq
  obtain ⟨b', a, ha, hab⟩ := Artin.exists_mul_eq_base hh (Algebra.IsIntegral.isIntegral (R := P) h)
  -- the point of `P` over `y`
  let zA : (Fin n → ℂ) → AffPt P := fun y => MvPolynomial.aeval y
  have hzA : ∀ y (q : P), zA y q = MvPolynomial.eval y q := fun y q => by
    change MvPolynomial.aeval y q = _
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom]
    rfl
  have hfib : ∀ y, fibPoly μ y = μ.map (zA y).toRingHom := fun y => by
    ext k; simp [fibPoly, coeff_map, hzA]
  have hcomp : ∀ w : AffPt B, (w : B →+* ℂ).comp (algebraMap P B) = (zA (coordPt g w)).toRingHom := by
    intro w
    ext q
    · change w (g (MvPolynomial.C _)) = (zA (coordPt g w)) (MvPolynomial.C _)
      rw [← MvPolynomial.algebraMap_eq, g.commutes, AlgHom.commutes, AlgHom.commutes]
    · show w (g (MvPolynomial.X _)) = MvPolynomial.aeval (coordPt g w) (MvPolynomial.X _)
      rw [MvPolynomial.aeval_X]; rfl
  have hFib : ∀ (w : AffPt B) y, coordPt g w = y → AffPt.comap (Artin.φAC P B) w = zA y := by
    intro w y hy
    refine MvPolynomial.algHom_ext fun i => ?_
    subst hy
    show w (g (MvPolynomial.X i)) = MvPolynomial.aeval (coordPt g w) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X]; rfl
  have hev : ∀ (w : AffPt B) (Q : P[X]), w (eval₂ (algebraMap P B) c Q) =
      eval₂ (zA (coordPt g w)).toRingHom (w c) Q := by
    intro w Q
    have := Polynomial.hom_eval₂ Q (algebraMap P B) (w : B →+* ℂ) c
    rw [hcomp w] at this
    exact this
  refine ⟨c, μ, r * a, hμ, mul_ne_zero hr ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := minpoly.aeval P c
    rwa [aeval_def, eval₂_eq_eval_map] at this
  · intro z
    have h0 := congrArg z (minpoly.aeval P c)
    rw [map_zero, aeval_def, hev] at h0
    rw [hfib, IsRoot.def, eval_map]
    exact h0
  · intro y hy
    have hz : zA y r ≠ 0 := by
      rw [hzA]; intro h0; apply hy; rw [map_mul, h0, zero_mul]
    rw [hfib, separable_def, ← isUnit_resultant_iff_isCoprime (hμ.map _),
      ← Artin.map_resultant_derivative (zA y) hμ]
    exact Ne.isUnit hz
  · intro y hy t
    have hz : zA y r ≠ 0 := by
      rw [hzA]; intro h0; apply hy; rw [map_mul, h0, zero_mul]
    constructor
    · intro ht
      rw [hfib] at ht
      obtain ⟨w, hw⟩ := Artin.exists_fibPt_of_root c hr _ hb (zA y) hz (t := t) ht
      refine ⟨w.1, ?_, hw⟩
      funext i
      have := congrArg (fun φ : AffPt P => φ (MvPolynomial.X i)) w.2
      have h' : (MvPolynomial.aeval y) (MvPolynomial.X i : P) = y i := MvPolynomial.aeval_X (R := ℂ) _ _
      exact this.trans h'
    · rintro ⟨z, rfl, rfl⟩
      rw [hfib, IsRoot.def, eval_map]
      have h0 := congrArg z (minpoly.aeval P c)
      rw [map_zero, aeval_def, hev] at h0
      exact h0
  · intro y hy w hw w' hw' hww'
    have hz : zA y r ≠ 0 := by
      rw [hzA]; intro h0; apply hy; rw [map_mul, h0, zero_mul]
    change coordPt g w = y at hw
    change coordPt g w' = y at hw'
    change w c = w' c at hww'
    refine AlgHom.ext fun x => ?_
    obtain ⟨Q, hQ⟩ := hb x
    have e1 := congrArg w hQ
    have e2 := congrArg w' hQ
    rw [aeval_def, hev, hw, map_mul, map_pow] at e1
    rw [aeval_def, hev, hw', map_mul, map_pow] at e2
    have hr1 : w (algebraMap P B r) = zA y r := by
      have := congrArg (fun φ : P →+* ℂ => φ r) (hcomp w)
      simpa [hw] using this
    have hr2 : w' (algebraMap P B r) = zA y r := by
      have := congrArg (fun φ : P →+* ℂ => φ r) (hcomp w')
      simpa [hw'] using this
    rw [hr1, hww'] at e1
    rw [hr2] at e2
    have := e1.symm.trans e2
    exact mul_left_cancel₀ (pow_ne_zero _ hz) this
  · intro z hz0
    have h1 := congrArg z hab
    rw [map_mul, hz0, zero_mul] at h1
    have h2 : MvPolynomial.eval (coordPt g z) a = 0 := (eval_coordPt g z a).trans h1.symm
    rw [map_mul, h2, mul_zero]

end AnalyticLocal

end StableAdams.EtaleHomotopyType
