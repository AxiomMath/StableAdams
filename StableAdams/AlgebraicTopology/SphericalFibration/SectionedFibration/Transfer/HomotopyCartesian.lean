module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clauses (2) and (3) as homotopy-cartesian squares, and their transfer

Clauses (2) and (3) of the definition of sectioned `X`-fibrations (Kitchloo, Definition 3.17) ask for **pointed fiberwise equivalences over a base map**:
`∏_s d_s^E : E_I^S(𝐧) → ∏_s E_{i_s}(𝟏)` over `∏ d_s^B`, and `p d^E : Q_{I,U}(𝐦) → E^{d_I U}_{dI}(𝐧)` over
`d^B : B_I(𝐦) → B_{dI}(𝐧)`. A fiberwise equivalence over a map is exactly a homotopy-cartesian square (with the
simplicial derived-pullback convention `StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian sSetFact`): the induced maps
of homotopy fibres over every point of the base are weak. Since the base maps are in general not weak
equivalences (e.g. `B_{(i,j)}(𝟐) → B_{(i+j)}(𝟏)`), this is **not** the total-map condition
"`p d^E` weak"; that condition only coincides with clause (3) when `d^B` is weak.

* `singProd_retrU`, `sprodMapU_comp`: the base square of clause (2);
* `Clause2HC`, `Clause3HC`: the two clauses as homotopy-cartesian squares (the pointedness parts are strict
  equalities, e.g. `quotSec_pd` for clause (3), independent of the model);
* **`clause2HC_iff`, `clause3HC_iff`**: for a map of Γ-spaces with rigid sections weak on every section, the
  clause holds for the source iff it holds for the target (`StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence`,
  with the rigid-quotient invariance `weq_rQuotMapH_of_weak` for clause (3));
* **`clause2HC_transfer`, `clause3HC_transfer`**: along any finite zigzag of equivalences.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

theorem sprodMapU_comp : ∀ {k : ℕ} {A B C : Fin k → SSet.{u}} (f : ∀ t, A t ⟶ B t) (g : ∀ t, B t ⟶ C t),
    sprodMapU f ≫ sprodMapU g = sprodMapU fun t => f t ≫ g t
  | 0, _, _, _, _, _ => Category.id_comp _
  | _ + 1, _, _, _, f, g => by
    change (f 0 ⊗ₘ sprodMapU fun t => f t.succ) ≫ (g 0 ⊗ₘ sprodMapU fun t => g t.succ) =
      (f 0 ≫ g 0) ⊗ₘ sprodMapU fun t => f t.succ ≫ g t.succ
    rw [MonoidalCategory.tensorHom_comp_tensorHom, sprodMapU_comp]

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

end

open CategoryTheory Limits MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
  StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open SSet.modelCategoryQuillen

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-! ### Clause (2) -/

section Two

variable {G : GradedGamma.{u}} (X : RigS G) {n k : ℕ} (I : Vec n) (S : RS n)
  (ds : Fin k → (FinPt.of n ⟶ FinPt.of 1))

/-- **The base square of clause (2)**: `∏ d^E` covers `∏ d^B`. -/
theorem singProd_retrU :
    singProd I S ds X ≫ (sprodMapU fun t => tgtRetr X (ds t) I S) = rretr X I S ≫ singProd I (zeroRS n) ds X := by
  rw [singProd, singProd, sprodLift_compU, comp_sprodLiftU]
  congr 1
  funext t
  exact (X.lift_lower (ds t) I (zeroRS_le n S)).symm

/-- **Clause (2)**: `∏_s d_s^E` is a fiberwise equivalence over `∏_s d_s^B` (a homotopy-cartesian square). -/
def Clause2HC : Prop :=
  ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact (sprodMapU fun t => tgtRetr X (ds t) I S)
    (singProd I (zeroRS n) ds X) (singProd I S ds X) (rretr X I S) (singProd_retrU X I S ds)

variable {G' : GradedGamma.{u}} {X} {Y : RigS G'} (h : RigSHom X Y)

theorem clause2HC_iff (hw : ∀ (m : ℕ) (J : Vec m) (V : RS m), SSetW.IsWeakEquivalence (h.φ m J V)) :
    Clause2HC X I S ds ↔ Clause2HC Y I S ds := by
  refine PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (sprodMapU fun t => h.φ 1 (MonoidGamma.push (ds t) I) (imageRS (ds t) I S)) (h.φ n I (zeroRS n))
    (sprodMapU fun t => h.φ 1 (MonoidGamma.push (ds t) I) (imageRS (ds t) I (zeroRS n))) (h.φ n I S)
    ?_ ?_ ?_ ?_ (weq_sprodMap _ fun t => hw _ _ _) (hw _ _ _) (weq_sprodMap _ fun t => hw _ _ _) (hw _ _ _)
  · rw [sprodMapU_comp, sprodMapU_comp]
    congr 1
    funext t
    exact h.φ_natural _ _ _
  · exact (singProd_natural I (zeroRS n) ds h).symm
  · exact (singProd_natural I S ds h).symm
  · exact h.φ_natural _ _ _

theorem clause2HC_transfer {A B : RigSObj.{u}} (hAB : RigSObj.WeaklyEquivalent A B) :
    Clause2HC A.X I S ds ↔ Clause2HC B.X I S ds := by
  induction hAB with
  | rel A B hr =>
    obtain ⟨h, he⟩ := hr
    exact clause2HC_iff I S ds (show RigSHom A.X B.X from h) he
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Two

/-! ### Clause (3) -/

section Three

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- **Clause (3)**: `p d^E : Q_{I,U}(𝐦) → E^{d_I U}_{dI}(𝐧)` is a fiberwise equivalence over
`d^B : B_I(𝐦) → B_{dI}(𝐧)` (a homotopy-cartesian square). -/
def Clause3HC : Prop :=
  ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact (tgtRetr X d I U) (X.lift d I (zeroRS m)) (pd X d I U)
    (rQuotProj X d I U) (pd_proj X d I U)

variable {G' : GradedGamma.{u}} {X} {Y : RigS G'} (h : RigSHom X Y)

theorem clause3HC_iff (hw : ∀ (k : ℕ) (J : Vec k) (V : RS k), SSetW.IsWeakEquivalence (h.φ k J V)) :
    Clause3HC X d I U ↔ Clause3HC Y d I U := by
  refine PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (h.φ n (MonoidGamma.push d I) (imageRS d I U)) (h.φ m I (zeroRS m))
    (h.φ n (MonoidGamma.push d I) (imageRS d I (zeroRS m))) (rQuotMapH h d I U)
    ?_ ?_ ?_ ?_ (hw _ _ _) (hw _ _ _) (hw _ _ _) (weq_rQuotMapH_of_weak d I U h fun V _ => hw m I V)
  · exact h.φ_natural _ _ _
  · exact h.φ_lift d I (zeroRS m)
  · exact (rQuotMapH_pd h d I U).symm
  · exact (rQuotMapH_proj h d I U).symm

theorem clause3HC_transfer {A B : RigSObj.{u}} (hAB : RigSObj.WeaklyEquivalent A B) :
    Clause3HC A.X d I U ↔ Clause3HC B.X d I U := by
  induction hAB with
  | rel A B hr =>
    obtain ⟨h, he⟩ := hr
    exact clause3HC_iff d I U (show RigSHom A.X B.X from h) he
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Three

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
