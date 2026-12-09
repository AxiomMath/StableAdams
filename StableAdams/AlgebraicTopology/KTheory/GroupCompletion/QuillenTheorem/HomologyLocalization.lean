module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.HomologyComparison
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.CommaAcyclic
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.GroupCompletion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localization theorem for `S⁻¹𝒰`, in every degree

Combining the group-completion statement for the telescope subcategory (`tDesc_bijective`) with the integral
homology isomorphism of the inclusion `𝒯 ⊂ S⁻¹𝒰` (`tValH_bijective`):

* **`sQuillen`**: for every `q`, `H_q(B_sing 𝒰) → H_q(B_sing S⁻¹𝒰)` is the localization at the powers of the line,
  `H_q(B_sing S⁻¹𝒰; ℤ) ≅ H_q(B_sing 𝒰; ℤ)[X⁻¹]`.
-/

noncomputable section

open Polynomial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- **localization theorem for `S⁻¹𝒰`**, in every degree. -/
theorem sQuillen (q : ℕ) : IsLocalizedModule (Submonoid.powers (X : ℤ[X])) (sUnitX q) :=
  sQuillen_of_tel q (tDesc_bijective q) (tValH_bijective q)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
