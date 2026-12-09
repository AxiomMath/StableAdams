module

public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic

@[expose] public section

/-!
# Γ-spaces over `𝒩`

The category `F[sSet_*]/𝒩` of Γ-spaces over the Γ-space of natural numbers. For `B` over `𝒩`
and `I ∈ ℕⁿ`, the fiber `B_I(𝐧)` is the preimage of `I` under `B(𝐧) → 𝒩(𝐧)`; since `𝒩(𝐧)` is
discrete, each fiber is a simplicial subset, and `B(𝐧) = ∐_{I ∈ ℕⁿ} B_I(𝐧)`.
-/

open CategoryTheory Opposite

namespace StableAdams.GammaSpaceHomotopyTheory

/-- Γ-spaces over `𝒩`. -/
abbrev GammaSpaceOverNat := Over natGammaSpace

namespace GammaSpaceOverNat

variable (B : GammaSpaceOverNat) (n : ℕ)

/-- The grading `B(𝐧)_K → ℕⁿ`. -/
def grade (K : SimplexCategoryᵒᵖ) (x : (B.left.obj.obj (FinPt.of n)).obj K) :
    MonoidGamma.Vec ℕ (FinPt.of n) :=
  ((B.hom.hom.app (FinPt.of n)).app K).toFun x

lemma grade_map {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : (B.left.obj.obj (FinPt.of n)).obj K) :
    B.grade n L (((B.left.obj.obj (FinPt.of n)).map θ).toFun x) = B.grade n K x :=
  PtSSet.app_naturality_toFun (B.hom.hom.app (FinPt.of n)) θ x

end GammaSpaceOverNat

end StableAdams.GammaSpaceHomotopyTheory
