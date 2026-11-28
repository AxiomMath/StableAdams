module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Quotient
public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced fibre algebras of a finite projection are finite over `ℂ[x₀]`

* `constCoh_eq_zero_of_homeo`: vanishing of `ConstCoh` transports along homeomorphisms;
* `zeroSet_radical`: an ideal and its radical have the same zero set;
* `fibCurveMap`, **`finite_fibCurveMap`**: the reduced fibre algebra `A ⧸ √(G xᵢ₊₁ - vᵢ)` is finite over `ℂ[x₀]`.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **Vanishing transports along homeomorphisms.** -/
lemma constCoh_eq_zero_of_homeo (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) (h : ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of Y)) n, c = 0)
    (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of X)) n) : c = 0 := by
  let eI := TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e
  apply (ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map eI.inv) n).1
  rw [map_zero]
  exact h _

variable {A : Type} [CommRing A] [Algebra ℂ A]

lemma zeroSet_radical (I : Ideal A) : zeroSet I = zeroSet I.radical := by
  ext x
  constructor
  · intro hx a ⟨n, hn⟩
    have := hx _ hn
    rw [map_pow] at this
    exact pow_eq_zero_iff'.1 this |>.1
  · intro hx a ha
    exact hx a (Ideal.le_radical ha)

variable {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (O : Set (Fin m → ℂ))

instance isReduced_quot_radical (I : Ideal A) : IsReduced (A ⧸ I.radical) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- The coordinate `x₀` of the reduced fibre algebra. -/
def fibCurveMap (v : Fin m → ℂ) : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] A ⧸ (fibIdeal G v).radical :=
  aeval fun _ => Ideal.Quotient.mk _ (G (X 0))

/-- The specialization `x₀ ↦ x₀`, `xᵢ₊₁ ↦ vᵢ`. -/
def fibSpec (v : Fin m → ℂ) : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  aeval (Fin.cons (X 0) fun i => C (v i))

lemma fibCurve_comp (v : Fin m → ℂ) :
    (Ideal.Quotient.mkₐ ℂ (fibIdeal G v).radical).comp G = (fibCurveMap G v).comp (fibSpec v) := by
  apply MvPolynomial.algHom_ext
  intro j
  cases j using Fin.cases with
  | zero => simp [fibCurveMap, fibSpec]
  | succ i =>
    simp only [AlgHom.comp_apply, fibSpec, aeval_X, Fin.cons_succ, fibCurveMap, aeval_C,
      Ideal.Quotient.mkₐ_eq_mk]
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    exact Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)

/-- **The reduced fibre algebra is finite over `ℂ[x₀]`.** -/
theorem finite_fibCurveMap (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (v : Fin m → ℂ) :
    ((fibCurveMap G v : MvPolynomial (Fin 1) ℂ →+* (A ⧸ (fibIdeal G v).radical))).Finite := by
  have h0 : ((Ideal.Quotient.mk (fibIdeal G v).radical).comp
      (G : MvPolynomial (Fin (m + 1)) ℂ →+* A)).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hG
  have h1 : ((fibCurveMap G v : MvPolynomial (Fin 1) ℂ →+* (A ⧸ (fibIdeal G v).radical)).comp
      (fibSpec v : MvPolynomial (Fin (m + 1)) ℂ →+* MvPolynomial (Fin 1) ℂ)).Finite := by
    have := congrArg (fun φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A ⧸ (fibIdeal G v).radical =>
      (φ : MvPolynomial (Fin (m + 1)) ℂ →+* A ⧸ (fibIdeal G v).radical)) (fibCurve_comp G v)
    simp only [AlgHom.comp_toRingHom] at this
    rw [← this]
    exact h0
  exact RingHom.Finite.of_comp_finite h1

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
