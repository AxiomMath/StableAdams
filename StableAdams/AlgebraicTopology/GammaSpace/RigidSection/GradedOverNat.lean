module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.GradedGammaSpace

@[expose] public section

/-!
# The grading of a graded Γ-space as a map to `𝒩`

For `G : GradedGamma.{0}` the grading is a map of Γ-spaces `G.E ⟶ 𝒩` (`GradedGamma.gradeHom`):

* the grading is pointed: the basepoint of `E(𝐧)` is `d^E` of the basepoint of `E(𝟎)` for `d : 𝟎 → 𝐧`
  (`grade_point`), so its grade is `d_* 0 = 0`;
* simplicial naturality is `grade_map`, because `𝒩(𝐧)` is constant;
* `Γ`-naturality is `grade_act`.
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace GradedGamma

variable (G : GradedGamma.{0})

/-- The zero grade vector, the basepoint of `𝒩(𝐧)`. -/
theorem grade_point (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    G.grade n K ((G.E.obj.obj (FinPt.of n)).obj K).point = (MonoidGamma.ptVec ℕ (FinPt.of n)).point := by
  rw [← G.E.act_point (FinPt.fromZero (FinPt.of n)) K, G.grade_act]
  have h0 : G.grade 0 K ((G.E.obj.obj (FinPt.of 0)).obj K).point = (MonoidGamma.ptVec ℕ (FinPt.of 0)).point :=
    Subsingleton.elim _ _
  rw [h0]
  exact ((MonoidGamma.pointedFunctor ℕ).map (FinPt.fromZero (FinPt.of n))).map_point

/-- **The grading as a map of Γ-spaces `E → 𝒩`.** -/
def gradeHom : G.E ⟶ natGammaSpace where
  hom :=
    { app Y :=
        { app K := ⟨G.grade Y.n K, G.grade_point Y.n K⟩
          naturality K L θ := Pointed.Hom.ext (funext fun x => G.grade_map Y.n θ x) }
      naturality Y Z d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => G.grade_act d K x)) }

end GradedGamma

variable (P : GradedTPC.{0}) {P' : GradedTPC.{0}} (hC : P'.ConstantSymmetry)
  (hpt : StableAdams.ConnectiveComplexKTheory.Graded.PointedLabels P')

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
