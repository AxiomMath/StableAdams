module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Object
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Hypotheses
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.WeakHausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed labels and weak Hausdorff coordinate spaces of the realized sphere models

* `pointedLabels_of_an`: for any block presentation, *labels fix the realized basepoint* follows
  from the degree-zero analytic statement `actAn (ptAn i ⦋0⦌) g = ptAn i ⦋0⦌` (realized action and
  basepoint are `actR`, `ptR`, `actR_mk`). This analytic statement is **not** a field of the graded
  algebraic permutative category; it is carried as the explicit hypothesis `hA`;
* `actAn_ptAn_of_basepointFixed`, `pointedLabels_of_basepointFixed`: the scheme-level
  `BasepointFixed` gives the analytic statement in every degree, hence pointed labels;
* `whY_realizedEN`, `whM_realizedEN`, `whY_realizedDGL`, `whM_realizedDGL`: for the realized
  `(E, N)` and `(D, GL)` models (`realizedEN`, `realizedDGL`), the coordinate spaces `YP`, `MP` are
  weak Hausdorff, from the value-unit inversion (`realizedEN_vui`, `realizedDGL_vui`) and the weak
  Hausdorffness of the May spaces (`whYP`, `whMP`); no Hausdorffness of a realization is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.BlockPres
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-- **Labels fix the realized basepoint**, from the degree-zero analytic statement. -/
theorem pointedLabels_of_an {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P)
    [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
    (hA : ∀ i (g : P.GP i), actAn (P.ptAn i (op (SimplexCategory.mk 0))) g = P.ptAn i (op (SimplexCategory.mk 0))) :
    PointedLabels (B.RR hG) := fun i g => by
  change B.actR i (B.ptR i) (show P.GP i from g) = B.ptR i
  exact (actR_mk (B := B) _ _ _ (show P.GP i from g)).trans
    (congrArg (fun z => B.mkR (SimplexCategory.mk 0) z StableAdams.SimplicialSpaceRealization.pt0) (hA i g))

/-- The scheme-level `BasepointFixed` gives the analytic basepoint statement in every degree. -/
theorem actAn_ptAn_of_basepointFixed {P : GradedPermCat (Over SpecC)} (hpt : P.BasepointFixed) (i : ℕ)
    (s : SimplexCategoryᵒᵖ) (g : P.GP i) : actAn (P.ptAn i s) g = P.ptAn i s := by
  unfold actAn ptAn
  rw [Equiv.apply_symm_apply]
  congr 1
  have h := hpt i s (T := 𝟙_ (Over SpecC)) (ptE _ g)
  rwa [show CartesianMonoidalCategory.toUnit (𝟙_ (Over SpecC)) = 𝟙 _ from
    CartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp] at h

/-- **Realized `PointedLabels` from `BasepointFixed`.** -/
theorem pointedLabels_of_basepointFixed {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P)
    [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)] (hpt : P.BasepointFixed) :
    PointedLabels (B.RR hG) :=
  pointedLabels_of_an B hG fun i g => actAn_ptAn_of_basepointFixed hpt i _ g

variable (n : ℕ) (I : JJ n → ℕ)

/-! ### Weak Hausdorff coordinate spaces -/

theorem whY_realizedEN : IsWeakHausdorff (YP realizedEN n I) := whYP _ n I fun _ _ => realizedEN_vui _
theorem whM_realizedEN : IsWeakHausdorff (MP realizedEN n I) := whMP _ n I fun _ _ => realizedEN_vui _
theorem whY_realizedDGL : IsWeakHausdorff (YP realizedDGL n I) := whYP _ n I fun _ _ => realizedDGL_vui _
theorem whM_realizedDGL : IsWeakHausdorff (MP realizedDGL n I) := whMP _ n I fun _ _ => realizedDGL_vui _

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset
