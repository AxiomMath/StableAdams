module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Preimage
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Orbit maps are weak equivalences (`rigid-fiber-orbit-weak-equivalences`, part 2)

* `cg_QFib`: `Q_b` is compactly generated (a closed subspace).
* `sP p i = p_{0,i} ∘ insᵢ : Yᵢ → E_{i, b}`, the singleton maps of `p ∈ P_b`, and `sP_ptd`: they are pointed homotopy
  equivalences. The orbit theorem itself is in OrbitFactor.lean.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  (H : RigidHyp Yf E) {b : Bse E}

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem cg_QFib (hB : StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (Bse E)) (b : Bse E) :
    UCompactlyGeneratedSpace.{u} (QFib Yf b) := by
  have : T1Space (Bse E) := hB.t1Space
  exact StableAdams.SimplicialSpaceRealization.uCompactlyGeneratedSpace_of_isClosed_subtype
    (isClosed_singleton.preimage (bQ Yf E).continuous)

/-- The singleton map of a point of `P_b`. -/
def sP (p : PFib H b) (i : Fin n) : C(Yf.Y i, Fib E (sing i) b) :=
  ⟨fun y => ⟨(pNat p).1 (sing i) (ins Yf i y), (pr_eval _ _ _).trans (bF_pNat H p)⟩,
    ((toCM ((pNat p).1 (sing i))).continuous.comp (continuous_ins Yf i)).subtype_mk _⟩

theorem sP_ptd (p : PFib H b) (i : Fin n) : IsPtdHE (sP H p i) (Yf.y₀ i) (secF E (sing i) b) :=
  isPtdHE_fib_congr _ (sing i) (bF_pNat H p) (sComp (pNat p) i) (sP H p i) (fun _ => rfl)
    ((isPtdHE_ins i).comp ((WithGeneratedByTopology.equiv p.1).2 (sing i)))

end StableAdams.ConnectiveComplexKTheory.Principalization
