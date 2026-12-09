module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Multisection
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.HypersurfaceMultisection
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hypersurface multisection over a base is closed

* `isClosed_restrictBase_hyperD`: the multisection `restrictBase (hyperD H) O` over `O` is closed in
  `O × ℂ`.
-/

noncomputable section

open Set Topology MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {m : ℕ}
  (O : Set (Fin m → ℂ))

lemma isClosed_restrictBase_hyperD (H : MvPolynomial (Fin (m + 1)) ℂ) :
    IsClosed (restrictBase (hyperD H) O) := by
  have hc : Continuous fun p : (Fin m → ℂ) × ℂ =>
      MvPolynomial.eval (Fin.cons p.2 p.1 : Fin (m + 1) → ℂ) H :=
    (MvPolynomial.continuous_eval H).comp (Continuous.finCons continuous_snd continuous_fst)
  have h1 : IsClosed (hyperD H) := isClosed_eq hc continuous_const
  exact h1.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
