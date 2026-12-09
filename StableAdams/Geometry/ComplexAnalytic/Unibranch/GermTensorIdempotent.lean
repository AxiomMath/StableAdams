module

public import StableAdams.Analysis.Complex.Germ.AtPoint
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic normality premise and evaluation of `B ⊗_P 𝒪_{y₀}` near a point

Let `g : P = ℂ[x₁, …, xₙ] → B` be finite and injective, with `B` an integrally closed domain of
finite type over `ℂ`. Write `𝒪 = anGermAt y₀` (a `P`-algebra through `polyAt y₀`) and
`B_𝒪 = B ⊗_P 𝒪`.

* **`AnalyticIdem`** (premise, not proved here): for every nonzero `r ∈ 𝒪`, an element `s ∈ B_𝒪`
  with `s² = r s` is a multiple `r e`, `e ∈ B_𝒪`. Idempotents of `B_𝒪[1/r]` lie in `B_𝒪`. This
  follows from analytic normality (Zariski: `B_𝒪` is integrally closed in its total ring of
  fractions) and is the algebraic core that remains after the sheet argument.
* `evalGerm x`: for `x ∈ AffPt B` over `y₀`, the `ℂ`-algebra map `B_𝒪 → Germ (𝓝 x) ℂ`,
  `b ⊗ f ↦ (z ↦ z b · f (π z))`.
* `evalGerm_mem_contGerm`: every element of the image is the germ of a function continuous at `x`.
-/

noncomputable section

open Filter Topology TensorProduct StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

/-- **Idempotents of `(B ⊗_P 𝒪_{y₀})[1/r]` lie in `B ⊗_P 𝒪_{y₀}`.** -/
def AnalyticIdem : Prop :=
  ∀ (n : ℕ) (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [IsIntegrallyClosed B]
    [Algebra.FiniteType ℂ B] (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B), Function.Injective g →
    g.toRingHom.Finite → ∀ y₀ : Fin n → ℂ,
      letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
      letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
      ∀ r : anGermAt y₀, r ≠ 0 → ∀ s : B ⊗[MvPolynomial (Fin n) ℂ] anGermAt y₀,
        s * s = ((1 : B) ⊗ₜ[MvPolynomial (Fin n) ℂ] r) * s →
          ∃ e : B ⊗[MvPolynomial (Fin n) ℂ] anGermAt y₀,
            ((1 : B) ⊗ₜ[MvPolynomial (Fin n) ℂ] r) * e = s

variable {n : ℕ} {B : Type} [CommRing B] [Algebra ℂ B]

/-- The coordinates of a point of `B` along `g`. -/
def coordPt (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (z : AffPt B) : Fin n → ℂ := fun i => z (g (MvPolynomial.X i))

lemma continuous_coordPt (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) : Continuous (coordPt g) :=
  continuous_pi fun i => AffPt.continuous_apply _

lemma eval_coordPt (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (z : AffPt B) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (coordPt g z) p = z (g p) := by
  have : (z : B →ₐ[ℂ] ℂ).comp g = MvPolynomial.aeval (coordPt g z) :=
    MvPolynomial.algHom_ext fun i => by simp [coordPt]
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => φ p) this
  simp only [AlgHom.comp_apply] at h
  rw [h, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  rfl

/-- A chosen analytic representative of a germ. -/
def anGermAt.rep {y₀ : Fin n → ℂ} (f : anGermAt y₀) : (Fin n → ℂ) → ℂ := f.2.choose

lemma anGermAt.rep_analyticAt {y₀ : Fin n → ℂ} (f : anGermAt y₀) : AnalyticAt ℂ (anGermAt.rep f) y₀ :=
  f.2.choose_spec.1

lemma anGermAt.rep_germ {y₀ : Fin n → ℂ} (f : anGermAt y₀) :
    ((anGermAt.rep f : (Fin n → ℂ) → ℂ) : Germ (𝓝 y₀) ℂ) = f := f.2.choose_spec.2

section eval

variable (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) {y₀ : Fin n → ℂ} {x : AffPt B} (hx : coordPt g x = y₀)

/-- Elements of `B` as germs at `x`. -/
def bGerm (x : AffPt B) : B →+* Germ (𝓝 x) ℂ where
  toFun b := ((fun z : AffPt B => z b) : Germ (𝓝 x) ℂ)
  map_one' := Germ.coe_eq.2 (Eventually.of_forall fun z => map_one z)
  map_mul' a b := Germ.coe_eq.2 (Eventually.of_forall fun z => map_mul z a b)
  map_zero' := Germ.coe_eq.2 (Eventually.of_forall fun z => map_zero z)
  map_add' a b := Germ.coe_eq.2 (Eventually.of_forall fun z => map_add z a b)

include hx in
lemma tendsto_coordPt : Tendsto (coordPt g) (𝓝 x) (𝓝 y₀) := by
  rw [← hx]; exact (continuous_coordPt g).continuousAt

/-- Analytic germs at `y₀` pulled back to germs at `x`. -/
def oGerm : anGermAt y₀ →+* Germ (𝓝 x) ℂ where
  toFun f := ((fun z : AffPt B => anGermAt.rep f (coordPt g z)) : Germ (𝓝 x) ℂ)
  map_one' := by
    refine Germ.coe_eq.2 ?_
    have h : anGermAt.rep (1 : anGermAt y₀) =ᶠ[𝓝 y₀] fun _ => (1 : ℂ) :=
      Germ.coe_eq.1 ((anGermAt.rep_germ (1 : anGermAt y₀)).trans rfl)
    exact (tendsto_coordPt g hx).eventually h
  map_mul' a b := by
    refine Germ.coe_eq.2 ?_
    have h : anGermAt.rep (a * b) =ᶠ[𝓝 y₀] anGermAt.rep a * anGermAt.rep b := by
      refine Germ.coe_eq.1 ?_
      rw [anGermAt.rep_germ, Germ.coe_mul, anGermAt.rep_germ, anGermAt.rep_germ]; rfl
    exact (tendsto_coordPt g hx).eventually h
  map_zero' := by
    refine Germ.coe_eq.2 ?_
    have h : anGermAt.rep (0 : anGermAt y₀) =ᶠ[𝓝 y₀] fun _ => (0 : ℂ) :=
      Germ.coe_eq.1 ((anGermAt.rep_germ (0 : anGermAt y₀)).trans rfl)
    exact (tendsto_coordPt g hx).eventually h
  map_add' a b := by
    refine Germ.coe_eq.2 ?_
    have h : anGermAt.rep (a + b) =ᶠ[𝓝 y₀] anGermAt.rep a + anGermAt.rep b := by
      refine Germ.coe_eq.1 ?_
      rw [anGermAt.rep_germ, Germ.coe_add, anGermAt.rep_germ, anGermAt.rep_germ]; rfl
    exact (tendsto_coordPt g hx).eventually h

include hx in
lemma oGerm_polyAt (p : MvPolynomial (Fin n) ℂ) : oGerm g hx (polyAt y₀ p) = bGerm x (g p) := by
  refine Germ.coe_eq.2 ?_
  have h : anGermAt.rep (polyAt y₀ p) =ᶠ[𝓝 y₀] fun y => MvPolynomial.eval y p := by
    refine Germ.coe_eq.1 ?_
    rw [anGermAt.rep_germ]; rfl
  filter_upwards [(tendsto_coordPt g hx).eventually h] with z hz
  rw [hz, eval_coordPt]

end eval

section evalTensor

variable (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) {y₀ : Fin n → ℂ} {x : AffPt B} (hx : coordPt g x = y₀)

/-- **Evaluation of `B ⊗_P 𝒪_{y₀}` near `x`.** -/
def evalGerm :
    letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
    B ⊗[MvPolynomial (Fin n) ℂ] anGermAt y₀ →+* Germ (𝓝 x) ℂ :=
  letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℂ) (Germ (𝓝 x) ℂ) := ((bGerm x).comp g.toRingHom).toAlgebra
  (Algebra.TensorProduct.lift
    ({ bGerm x with commutes' := fun _ => rfl } : B →ₐ[MvPolynomial (Fin n) ℂ] Germ (𝓝 x) ℂ)
    ({ oGerm g hx with commutes' := fun p => oGerm_polyAt g hx p } :
      anGermAt y₀ →ₐ[MvPolynomial (Fin n) ℂ] Germ (𝓝 x) ℂ)
    (fun _ _ => Commute.all _ _)).toRingHom

lemma evalGerm_tmul (b : B) (f : anGermAt y₀) :
    letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
    evalGerm g hx (b ⊗ₜ f) = bGerm x b * oGerm g hx f := rfl

/-- Germs at `x` of functions continuous at `x`. -/
def contGerm (x : AffPt B) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {φ | ∃ f : AffPt B → ℂ, ContinuousAt f x ∧ (f : Germ (𝓝 x) ℂ) = φ}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  one_mem' := ⟨fun _ => 1, continuousAt_const, rfl⟩
  zero_mem' := ⟨fun _ => 0, continuousAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

/-- **Evaluated elements are continuous at `x`.** -/
theorem evalGerm_mem_contGerm :
    letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
    ∀ s : B ⊗[MvPolynomial (Fin n) ℂ] anGermAt y₀, evalGerm g hx s ∈ contGerm x := by
  letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
  intro s
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact (contGerm x).zero_mem
  | tmul b f =>
    rw [evalGerm_tmul]
    refine (contGerm x).mul_mem ⟨fun z => z b, (AffPt.continuous_apply b).continuousAt, rfl⟩
      ⟨fun z => anGermAt.rep f (coordPt g z), ?_, rfl⟩
    have h1 : ContinuousAt (anGermAt.rep f) (coordPt g x) := by
      rw [hx]; exact (anGermAt.rep_analyticAt f).continuousAt
    exact h1.comp (continuous_coordPt g).continuousAt
  | add a b ha hb => rw [map_add]; exact (contGerm x).add_mem ha hb

end evalTensor

end AnalyticLocal

end StableAdams.EtaleHomotopyType
