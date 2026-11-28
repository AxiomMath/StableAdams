module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.NatTransComparison
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.ComparisonTrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The standing hypotheses of rigid principalization

`rigid-fiber-mapping-space-conventions`: `RigidHyp Yf E` records, for a diagram `E : Rig n ⥤ TopCat` with
compactly generated values (`[∀ S, IsGeneratedBy tests (E S)]`):

* `wh`: every `E(S)` is weak Hausdorff (CGWH values);
* `reedy`: `E` is Reedy fibrant (every matching map is an ordinary Serre fibration);
* `cwB`: `B = E({0})` has CW type (a specified homotopy equivalence to a Hausdorff CW complex; retained,
  not used by the proofs);
* `ser`: every `E(S) → B` is a sectioned Serre fibration;
* `fibType`: every strict fibre `E(S)_b` has the pointed homotopy type of `F(S)`;
* `fibW`: every coordinate comparison `r_S : E(S) → K(S)` is a weak equivalence on every fibre.

`rmap_weak`: then every `r_S` is a cubical weak homotopy equivalence (same-base fibrewise comparison of
the Serre fibrations `E(S) → B` and `K(S) → B`), the second clause of
`rigid-singleton-product-relative-matching`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ}

theorem kBase_comp_rmap (E : Rig n ⥤ TopCat.{u}) [∀ S, IsGeneratedBy tests.{u} (E.obj S)] (S : Rig n) :
    (kBase E S).comp (rmap E S) = pr E S := rfl

/-- **The standing hypotheses.** -/
structure RigidHyp (Yf : CWFactors.{u} n) (E : Rig n ⥤ TopCat.{u}) [∀ S, IsGeneratedBy tests.{u} (E.obj S)] :
    Prop where
  wh : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (E.obj S)
  reedy : IsReedyFibrant E
  cwB : ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : Topology.CWComplex (univ : Set Z)),
    Nonempty (ContinuousMap.HomotopyEquiv (Bse E) Z)
  ser : ∀ S, IsSerreFibration (pr E S)
  fibType : ∀ S (b : Bse E), ∃ v : C(Fib E S b, Fobj Yf S), IsPtdHE v (secF E S b) (ptF Yf S)
  fibW : ∀ S (b : Bse E), IsCubicalWeakEquivalence (fiberMap (rmap E S) (kBase_comp_rmap E S) b)

variable {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

/-- **Every `r_S` is a weak equivalence.** -/
theorem rmap_weak (H : RigidHyp Yf E) (S : Rig n) : IsCubicalWeakEquivalence (rmap E S) :=
  isCubicalWeakEquivalence_of_fiberMap (H.ser S) (isSerreFibration_kBase E H.ser S) _
    (kBase_comp_rmap E S) (H.fibW S)

/-- **`ρ` is a trivial Serre fibration** under the standing hypotheses. -/
theorem rho_trivial (H : RigidHyp Yf E) (m : ℕ) : HasRLPSet (cubeBoundary m) (rhoK Yf E) :=
  rho_hasRLPSet Yf E H.reedy (rmap_weak H) m

end StableAdams.ConnectiveComplexKTheory.Principalization
