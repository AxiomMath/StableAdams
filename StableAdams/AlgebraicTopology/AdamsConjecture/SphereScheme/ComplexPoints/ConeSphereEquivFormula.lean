module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.ConeSphereEquiv
import all Mathlib.Basic.Real.Basic
import all Mathlib.Order.InitialSeg
import all StableAdams.Topology.Category.CGWH.Smash.FiniteHomotopyInvariance
import all StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence

@[expose] public section

/-!
# Full finite-smash and sphere/cone statements

* The actual smash map `⋀ fᵢ` on k-product smashes of factors in an arbitrary universe `u` is
  functorial (tuple, identity, composition and basepoint equations).
* For a nonempty finite family of based homotopy equivalences of well-pointed Hausdorff compactly
  generated spaces, `⋀ fᵢ` is a pointed homotopy equivalence with inverse the smash of the chosen
  based inverses and inverse homotopies the simultaneous coordinate homotopies (jointly continuous
  on `KSmash × I`, fixing the basepoint); in addition both smashes are Hausdorff and compactly
  generated with closed-HEP fat wedges and point-cofibration basepoints.
* The sphere smash `S^{d₁} ∧ ⋯ ∧ S^{d_r}` (k-product convention) is pointedly homeomorphic to
  `S^{d₁+⋯+d_r}` by block concatenation of cube coordinates, and it satisfies the same side
  conclusions; the last poles are point cofibrations (stereographic chart).
* The cone `M(ℂ^i ∖ 0 ↪ ℂ^i)`, `Σ^u ℂ^×` and their positive smash powers are Hausdorff compactly
  generated with point-cofibration basepoints, and the cone ends are closed HEP.
-/

open Topology Set unitInterval CompactCoherentification

namespace StableAdams.AlgebraicPermutativeCategories

universe u w

/-! ### Euclidean sphere smashes -/

/-! ### The analytic cone models -/

instance compactlyGeneratedSpace_upunct (i : ℕ) : CompactlyGeneratedSpace (Upunct i) := by
  have : LocallyCompactSpace (Upunct i) := isOpen_compl_singleton.locallyCompactSpace
  infer_instance

/-- The cone-level sphere equivalences record their actual maps: `M(U_i ↪ ℂ^i) ≃ S^{2i}` starts
with the collapse `q` (identity on interval representatives, the `ℂ^i` end to `v₊`), and the smash
power of the collapse is the actual smash map of `q` on tuples. -/
theorem conePunctEquiv_toFun_spec {i : ℕ} (hi : 0 < i) :
    (∀ x, (conePunctEquiv hi).toFun x = (suspPunctEquiv hi).toFun (ConeTop.collapse (punctIncl i) x)) ∧
    (∀ (j : ℕ) (a : ∀ _ : Fin j, Cone (punctIncl 1)),
      (zSmashPowEquiv j).toFun (KSmash.mk _ _ a) =
        KSmash.mk _ _ fun k => ConeTop.collapse (punctIncl 1) (a k)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

end StableAdams.AlgebraicPermutativeCategories
