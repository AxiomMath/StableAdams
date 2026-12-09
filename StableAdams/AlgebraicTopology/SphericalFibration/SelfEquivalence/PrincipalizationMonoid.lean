module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.SelfEquivalenceTuple
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.CompactOpenComparison
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.TwoSidedBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The self-equivalence labels and the principalization monoid

For CW factors `Yᵢ`, the label tuples `∏ᵢ hAut_*(Yᵢ)` of the May coordinates (`SEq`, compact-test model) and
the principalization monoid `G = k(∏ᵢ hAut_*(Yᵢ))` (`GK`, subspace of the compact-test mapping
spaces) correspond:

* `ofGK`: the inverse of `tupleGK` (the identity on underlying maps), `sv_ofGK`;
* `tupleGK_ofGK`, `ofGK_tupleGK`; `continuous_ofGK_apply` (through the compact-open identification
  `homHomeomorphCompactOpen` and `continuous_ofPT`);
* `ofGK_mul`, `ofGK_one`: the correspondence is multiplicative and unital.
-/

open CategoryTheory Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidMap
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.PrincipalizationUnitCorrection

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable {n : ℕ} (Yf : CWFactors.{u} n)

/-- The coordinate `hAut_*(Yᵢ)` of a point of `G`, in the compact-test label model. -/
def ofGK (g : GK Yf) (i : Fin n) : SEq (Yf.y₀ i) :=
  mkS (toCM (gt g i)) ((WithGeneratedByTopology.equiv g).2 i).1 ((WithGeneratedByTopology.equiv g).2 i).2

theorem sv_ofGK (g : GK Yf) (i : Fin n) (y : Yf.Y i) : sv (ofGK Yf g i) y = gt g i y := rfl

theorem tupleGK_ofGK (g : GK Yf) : tupleGK Yf (ofGK Yf g) = g := by
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  funext i
  exact DFunLike.ext _ _ fun _ => rfl

theorem ofGK_tupleGK (g : ∀ i, SEq (Yf.y₀ i)) : ofGK Yf (tupleGK Yf g) = g :=
  funext fun _ => seq_ext fun _ => rfl

theorem continuous_ofGK_apply (i : Fin n) : Continuous fun g : GK Yf => ofGK Yf g i := by
  have h0 : Continuous fun g : GK Yf => gt g i :=
    (continuous_apply i).comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)
  have h1 : Continuous fun g : GK Yf => toCM (gt g i) :=
    (homHomeomorphCompactOpen (A := Yf.Y i) (Z := Yf.Y i)).continuous.comp h0
  have h2 : Continuous fun g : GK Yf => (show PtTransport.HAut (Yf.y₀ i) from
      (⟨toCM (gt g i), ((WithGeneratedByTopology.equiv g).2 i).1, ((WithGeneratedByTopology.equiv g).2 i).2⟩ :
        PtTransport.HAutSub (Yf.y₀ i))) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (GK Yf) (PtTransport.HAutSub (Yf.y₀ i)) _).1
      (h1.subtype_mk _)
  exact (continuous_ofPT (a₀ := Yf.y₀ i)).comp h2

theorem ofGK_mul (g h : GK Yf) : ofGK Yf (g * h) = fun i => ofGK Yf g i * ofGK Yf h i := by
  have e := tupleGK_mul Yf (ofGK Yf g) (ofGK Yf h)
  rw [tupleGK_ofGK, tupleGK_ofGK] at e
  rw [← e, ofGK_tupleGK]

theorem ofGK_one : ofGK Yf 1 = fun _ => 1 := by
  rw [← tupleGK_one Yf, ofGK_tupleGK]

end StableAdams.SectionedFibrationClassification.CBar
