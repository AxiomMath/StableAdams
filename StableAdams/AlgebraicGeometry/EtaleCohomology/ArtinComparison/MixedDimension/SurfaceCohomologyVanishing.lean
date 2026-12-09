module

public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Serre fibrations and homeomorphisms of the total space

* `serre_precomp_homeo`: a Serre fibration precomposed with a homeomorphism onto its total space is
  a Serre fibration.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.ArithmeticFractureSquare.Serre MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- **Serre fibrations precompose with homeomorphisms of the total space.** -/
lemma serre_precomp_homeo {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
    {p : C(E, B)} (hp : IsSerreFibration p) (e : E' ≃ₜ E) : IsSerreFibration (p.comp (e : C(E', E))) := by
  intro m g H hH
  obtain ⟨L, hL0, hL⟩ := hp m ((e : C(E', E)).comp g) H fun x => hH x
  refine ⟨(e.symm : C(E, E')).comp L, fun x => ?_, ?_⟩
  · show e.symm (L (x, 0)) = g x
    rw [hL0]; exact e.symm_apply_apply _
  · ext y
    show p (e (e.symm (L y))) = H y
    rw [e.apply_symm_apply]
    exact congrArg (fun f : C(_, B) => f y) hL

variable {A : Type} [CommRing A] [Algebra ℂ A] (G : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] A)
  {δ : MvPolynomial (Fin 1) ℂ} (hδ : δ ≠ 0) (t : ℝ)

variable {n : ℕ}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
