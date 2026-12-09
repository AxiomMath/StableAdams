module

public import Mathlib.Topology.UnitInterval
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Presentations of the mapping-path space and its endpoint fiber

* The product/subtype fiber `P(f; y₀)` is homeomorphic to the literal endpoint fiber of `M_f`
  (ordinary subspace topology), also with an external parameter.
* For a compact Hausdorff interval model `J ≃ₜ I` in the test universe, the `k`-ification of `M_f`
  (resp. `P(f; y₀)`) is homeomorphic, by the formula `(x, γ) ↦ (x, γ)`, to the `k`-ification of the
  same subspace of the compact-test exponential `X ×ₖ [J, Y]ₖ`. The homeomorphisms commute with
  the projection to `kX`, the endpoint map to `kY`, the constant-path inclusion, the inclusion of
  the fiber, and the chosen points.
-/

open unitInterval Topology StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.PathModels

/-! ### Ordinary presentations -/

/-! ### Transport of `k`-ification along test-continuity-preserving bijections -/

section TestIff

variable {A : Type v} {B : Type w} {C : Type x} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]

/-- `g` preserves and reflects continuity of compact Hausdorff test maps. -/
def TestIff (g : A → B) : Prop :=
  ∀ (K : CompHaus.{u}) (φ : tests K → A), Continuous φ ↔ Continuous (g ∘ φ)

/-- A bijection preserving and reflecting continuity of test maps is a homeomorphism of the
`k`-ifications. -/
def kifyHomeomorphOfTestIff (e : A ≃ B) (he : TestIff.{u} e) : kify.{u} A ≃ₜ kify.{u} B where
  toEquiv := WithGeneratedByTopology.equiv.trans (e.trans WithGeneratedByTopology.equiv.symm)
  continuous_toFun := continuous_of_kify fun K φ =>
    continuous_symm_comp (g := e ∘ φ) ((he K φ).1 φ.continuous)
  continuous_invFun := continuous_of_kify fun K φ => continuous_symm_comp (g := e.symm ∘ φ)
    ((he K (e.symm ∘ φ)).2 (by
      have : e ∘ (e.symm ∘ φ) = φ := funext fun k => e.apply_symm_apply (φ k)
      rw [this]; exact φ.continuous))

@[simp] theorem kifyHomeomorphOfTestIff_apply (e : A ≃ B) (he : TestIff.{u} e) (a : kify.{u} A) :
    kifyHomeomorphOfTestIff e he a =
      WithGeneratedByTopology.equiv.symm (e (WithGeneratedByTopology.equiv a)) := rfl

@[simp] theorem kifyHomeomorphOfTestIff_symm_apply (e : A ≃ B) (he : TestIff.{u} e)
    (b : kify.{u} B) :
    (kifyHomeomorphOfTestIff e he).symm b =
      WithGeneratedByTopology.equiv.symm (e.symm (WithGeneratedByTopology.equiv b)) := rfl

end TestIff

/-! ### The exponential presentation -/

/-! ### The two interval models -/

instance isGeneratedBy_unitInterval : IsGeneratedBy tests.{0} I :=
  isGeneratedBy_of_locallyCompact I

instance isGeneratedBy_ulift_unitInterval : IsGeneratedBy tests.{u} (ULift.{u} I) :=
  isGeneratedBy_of_locallyCompact (ULift.{u} I)

end StableAdams.ArithmeticFractureSquare.PathModels
