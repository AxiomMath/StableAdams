module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Germ.AtOrigin

@[expose] public section

/-!
# Analytic germs at an arbitrary point

`anGermAt y₀` is the subring of `Germ (𝓝 y₀) ℂ` of germs of functions analytic at `y₀`, an
`ℂ`-algebra, with `polyAt y₀ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] anGermAt y₀` sending `p` to the germ of
`y ↦ p(y)`.
-/

noncomputable section

open Filter Topology

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {n : ℕ}

/-- **Germs at `y₀` of analytic functions.** -/
def anGermAt (y₀ : Fin n → ℂ) : Subring (Germ (𝓝 y₀) ℂ) where
  carrier := {g | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f y₀ ∧ (f : Germ (𝓝 y₀) ℂ) = g}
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

/-- The germ of an analytic function. -/
def anGermAt.mk {y₀ : Fin n → ℂ} (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f y₀) : anGermAt y₀ :=
  ⟨f, f, hf, rfl⟩

/-- The constants. -/
def anGermAt.constHom (y₀ : Fin n → ℂ) : ℂ →+* anGermAt y₀ where
  toFun c := anGermAt.mk (fun _ => c) analyticAt_const
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance (y₀ : Fin n → ℂ) : Algebra ℂ (anGermAt y₀) := (anGermAt.constHom y₀).toAlgebra

lemma anGermAt.mk_mul {y₀ : Fin n → ℂ} {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f y₀)
    (hg : AnalyticAt ℂ g y₀) : anGermAt.mk (f * g) (hf.mul hg) = anGermAt.mk f hf * anGermAt.mk g hg :=
  rfl

lemma anGermAt.mk_add {y₀ : Fin n → ℂ} {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f y₀)
    (hg : AnalyticAt ℂ g y₀) : anGermAt.mk (f + g) (hf.add hg) = anGermAt.mk f hf + anGermAt.mk g hg :=
  rfl

/-- **Polynomials as analytic germs at `y₀`.** -/
def polyAt (y₀ : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] anGermAt y₀ where
  toFun p := anGermAt.mk (fun y => MvPolynomial.eval y p) (by
    simpa using analyticAt_mvPolynomial_eval p 0 y₀)
  map_one' := by apply Subtype.ext; exact Germ.coe_eq.2 (Eventually.of_forall fun y => by simp)
  map_mul' p q := by apply Subtype.ext; exact Germ.coe_eq.2 (Eventually.of_forall fun y => by simp)
  map_zero' := by apply Subtype.ext; exact Germ.coe_eq.2 (Eventually.of_forall fun y => by simp)
  map_add' p q := by apply Subtype.ext; exact Germ.coe_eq.2 (Eventually.of_forall fun y => by simp)
  commutes' c := by apply Subtype.ext; exact Germ.coe_eq.2 (Eventually.of_forall fun y => by simp)

end AnalyticLocal

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {n : ℕ}

/-- Functions analytic at `y₀`. -/
def anFun (y₀ : Fin n → ℂ) : Subring ((Fin n → ℂ) → ℂ) where
  carrier := {f | AnalyticAt ℂ f y₀}
  mul_mem' := fun ha hb => ha.mul hb
  add_mem' := fun ha hb => ha.add hb
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const
  neg_mem' := fun ha => ha.neg

/-- **Germs of analytic functions.** -/
def germHom (y₀ : Fin n → ℂ) : anFun y₀ →+* anGermAt y₀ where
  toFun f := anGermAt.mk f.1 f.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma germHom_eq_zero_iff {y₀ : Fin n → ℂ} (f : anFun y₀) :
    germHom y₀ f = 0 ↔ (f : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 y₀] 0 := by
  constructor
  · intro h; exact Germ.coe_eq.1 (congrArg Subtype.val h)
  · intro h; exact Subtype.ext (Germ.coe_eq.2 h)

/-- **Evaluation at a point.** -/
def evalFun (y₀ y : Fin n → ℂ) : anFun y₀ →+* ℂ where
  toFun f := f.1 y
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Polynomials as analytic functions. -/
def polyFun (y₀ : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →+* anFun y₀ where
  toFun p := ⟨fun y => MvPolynomial.eval y p, show AnalyticAt ℂ _ y₀ by
    simpa using analyticAt_mvPolynomial_eval p 0 y₀⟩
  map_one' := by ext; simp
  map_mul' p q := by ext; simp
  map_zero' := by ext; simp
  map_add' p q := by ext; simp

lemma germHom_polyFun (y₀ : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    germHom y₀ (polyFun y₀ p) = polyAt y₀ p := rfl

lemma evalFun_polyFun (y₀ y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    evalFun y₀ y (polyFun y₀ p) = MvPolynomial.eval y p := rfl

end AnalyticLocal

end StableAdams.EtaleHomotopyType
