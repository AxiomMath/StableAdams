module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Germ
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The ring of germs of analytic functions at a point of `ℂⁿ`

`anGerm n` is the `ℂ`-subalgebra of `Germ (𝓝 0) ℂ` consisting of germs of functions
`(Fin n → ℂ) → ℂ` analytic at `0`. This is the actual ring of analytic germs (not a formal or
coefficientwise model): two analytic functions define the same element exactly when they agree near
`0`.

* `anGerm.val` evaluates a germ at `0`; it is a `ℂ`-algebra map.
* `anGerm` is a local ring: a germ is a unit exactly when its value at `0` is nonzero, by
  `AnalyticAt.inv`.
* `polyGerm y₀ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] anGerm n` sends `p` to the germ of `z ↦ p(y₀ + z)`.
-/

noncomputable section

open Filter Topology

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable (n : ℕ)

/-- **The ring of germs at `0` of analytic functions on `ℂⁿ`.** -/
def anGerm : Subring (Germ (𝓝 (0 : Fin n → ℂ)) ℂ) where
  carrier := {g | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

/-- The constants. -/
def anGerm.constHom : ℂ →+* anGerm n where
  toFun c := ⟨((fun _ => c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ),
    fun _ => c, analyticAt_const, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Algebra ℂ (anGerm n) := (anGerm.constHom (n := n)).toAlgebra

variable {n}

lemma mem_anGerm {g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ} :
    g ∈ anGerm n ↔ ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ _ ℂ) = g := Iff.rfl

/-- The germ of an analytic function. -/
def anGerm.mk (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) : anGerm n := ⟨f, f, hf, rfl⟩

/-- A chosen analytic representative. -/
def anGerm.rep (g : anGerm n) : (Fin n → ℂ) → ℂ := g.2.choose

lemma anGerm.rep_analyticAt (g : anGerm n) : AnalyticAt ℂ (anGerm.rep g) 0 := g.2.choose_spec.1

lemma anGerm.rep_germ (g : anGerm n) : (anGerm.rep g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = g :=
  g.2.choose_spec.2

/-- The value at `0`. -/
def anGerm.val : anGerm n →ₐ[ℂ] ℂ where
  toFun g := (g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ).value
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨f, -, hf⟩ := g.2; obtain ⟨k, -, hk⟩ := h.2
    change ((g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * h).value = _
    rw [← hf, ← hk]; rfl
  map_zero' := rfl
  map_add' g h := by
    obtain ⟨f, -, hf⟩ := g.2; obtain ⟨k, -, hk⟩ := h.2
    change ((g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) + h).value = _
    rw [← hf, ← hk]; rfl
  commutes' c := rfl

lemma anGerm.val_eq_rep (g : anGerm n) : anGerm.val g = anGerm.rep g 0 := by
  change (g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ).value = _
  rw [← anGerm.rep_germ g]; rfl

/-- **Germs with nonzero value are units.** -/
lemma anGerm.isUnit_of_val_ne_zero {g : anGerm n} (hg : anGerm.val g ≠ 0) : IsUnit g := by
  rw [anGerm.val_eq_rep] at hg
  have ha := anGerm.rep_analyticAt g
  refine IsUnit.of_mul_eq_one (anGerm.mk (fun z => (anGerm.rep g z)⁻¹) (ha.inv hg)) ?_
  apply Subtype.ext
  change (g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * ((fun z => (anGerm.rep g z)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ) = 1
  rw [← anGerm.rep_germ g]
  change ((fun z => anGerm.rep g z * (anGerm.rep g z)⁻¹ : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
    ((fun _ => (1 : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
  refine Germ.coe_eq.2 ?_
  filter_upwards [ha.continuousAt.eventually_ne hg] with z hz
  exact mul_inv_cancel₀ hz

lemma anGerm.val_ne_zero_of_isUnit {g : anGerm n} (hg : IsUnit g) : anGerm.val g ≠ 0 :=
  fun h => by simpa [h] using (hg.map anGerm.val).ne_zero

instance : IsLocalRing (anGerm n) :=
  IsLocalRing.of_nonunits_add fun a b ha hb hab => by
    have h1 : anGerm.val a = 0 := by
      by_contra h; exact ha (anGerm.isUnit_of_val_ne_zero h)
    have h2 : anGerm.val b = 0 := by
      by_contra h; exact hb (anGerm.isUnit_of_val_ne_zero h)
    exact anGerm.val_ne_zero_of_isUnit hab (by rw [map_add, h1, h2, add_zero])

/-- Polynomial functions are analytic. -/
lemma analyticAt_mvPolynomial_eval (p : MvPolynomial (Fin n) ℂ) (y₀ z : Fin n → ℂ) :
    AnalyticAt ℂ (fun w : Fin n → ℂ => MvPolynomial.eval (y₀ + w) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    have := hp.add hq
    simp only [map_add]
    exact this
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply]
    refine hp.mul (analyticAt_const.add ?_)
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt z

/-- **Polynomials as analytic germs at `y₀`.** -/
def polyGerm (y₀ : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] anGerm n where
  toFun p := anGerm.mk (fun w => MvPolynomial.eval (y₀ + w) p) (analyticAt_mvPolynomial_eval p y₀ 0)
  map_one' := by apply Subtype.ext; change (((fun w => MvPolynomial.eval (y₀ + w) 1 : (Fin n → ℂ) → ℂ)) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 1; simp; rfl
  map_mul' p q := by apply Subtype.ext; change (((fun w => MvPolynomial.eval (y₀ + w) (p * q) : (Fin n → ℂ) → ℂ)) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = _; simp only [map_mul]; rfl
  map_zero' := by apply Subtype.ext; change (((fun w => MvPolynomial.eval (y₀ + w) 0 : (Fin n → ℂ) → ℂ)) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0; simp; rfl
  map_add' p q := by apply Subtype.ext; change (((fun w => MvPolynomial.eval (y₀ + w) (p + q) : (Fin n → ℂ) → ℂ)) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = _; simp only [map_add]; rfl
  commutes' c := by apply Subtype.ext; change (((fun w => MvPolynomial.eval (y₀ + w) (MvPolynomial.C c) : (Fin n → ℂ) → ℂ)) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = _; simp; rfl

end AnalyticLocal

end StableAdams.EtaleHomotopyType
