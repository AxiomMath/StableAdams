module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Monoid
public import StableAdams.Topology.Homotopy.MappingPathSpace.Presentations
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The monoid `G = ∏ᵢ hAut_*(Yᵢ)` as a `k`-product of the factor monoids

The factor monoids are the `k`-subspaces `hAutK i = k(hAut_*(Yᵢ))` of based self homotopy
equivalences. `gkHomeo : G ≃ₜ k(∏ᵢ hAutK i)` (`kifyHomeomorphOfTestIff`, `testIff_gEquiv`: a
compact test map into the subspace of the product is the same as one into each factor).
-/

open CategoryTheory Set Topology StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-! ### The monoid `G` as a `k`-product of the factor monoids -/

variable {n : ℕ} (Yf : CWFactors.{u} n)

/-- The factor monoid space `hAut_*(Yᵢ)`, a `k`-subspace. -/
abbrev hAutK (i : Fin n) : Type u := kify.{u} (hAutSet Yf i)

variable {Yf}

/-- `G ≃ ∏ᵢ hAutK i` on points. -/
def gEquiv : GSet Yf ≃ (∀ i, hAutK Yf i) where
  toFun g i := WithGeneratedByTopology.equiv.symm ⟨g.1 i, g.2 i⟩
  invFun h := ⟨fun i => (WithGeneratedByTopology.equiv (h i)).1, fun i => (WithGeneratedByTopology.equiv (h i)).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem testIff_gEquiv : StableAdams.ArithmeticFractureSquare.PathModels.TestIff.{u} (gEquiv (Yf := Yf)) := by
  intro K φ
  constructor
  · intro hφ
    refine continuous_pi fun i => ?_
    refine (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u})
      (fun k => (⟨(φ k).1 i, (φ k).2 i⟩ : hAutSet Yf i))).2 ?_
    exact Continuous.subtype_mk ((continuous_apply i).comp (continuous_subtype_val.comp hφ)) _
  · intro hφ
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun k => (gEquiv (φ k)) i := (continuous_apply i).comp hφ
    have h2 := (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u})
      (fun k => (⟨(φ k).1 i, (φ k).2 i⟩ : hAutSet Yf i))).1 h1
    exact continuous_subtype_val.comp h2

/-- **`G ≃ₜ k(∏ᵢ hAut_*(Yᵢ))`.** -/
def gkHomeo : GK Yf ≃ₜ kify.{u} (∀ i, hAutK Yf i) :=
  StableAdams.ArithmeticFractureSquare.PathModels.kifyHomeomorphOfTestIff (gEquiv (Yf := Yf)) testIff_gEquiv

end StableAdams.ConnectiveComplexKTheory.Principalization
