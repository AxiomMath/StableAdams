module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.HypercoverLocalSections
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.TripleDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.RowReduction
public import StableAdams.CategoryTheory.Sites.Hypercover.AugmentedCechNerve
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CoskeletonTower
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.RowHypercover
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.CechCoskeletal
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic descent for the singular Čech middle object

Let `A` be a rigid cover of a complex scheme `Z` (`Ω = ℂ`). The analytic row of the Čech nerve of
`A.totalMap`, augmented to `Z^{an}`, is a hypercovering by local continuous sections:

* in degree `0` the term is the one-fold fibre product, identified with `A.total` by its
  projection (`cechZeroIso`), and the analytic points of `A.totalMap` form a surjective local
  homeomorphism (`AnRow.hasLocalSections_of_total`);
* every scheme matching map of the Čech nerve is an isomorphism (`CechCosk`), so its analytic
  point map is a homeomorphism and has global continuous sections.

Hence (`isHypercover_cechRow`) the generic unbounded hypercover descent applies to every row of the
lifted bisimplicial Čech object of a simplicial rigid cover `U` of `X_• ⋙ Over.forget`:

* `analyticCechDescentWE X U`: the augmentation `τc : S_c(U) ⟶ diag Sing (X^{an})` is a weak
  equivalence;
* `isWeak_singCechAug X U`: so is `singCechAug` at `U` (the same map, `scSingCechIso`).

No finite-type, separatedness, properness or Hausdorff hypothesis and no global section is used.
This is objectwise descent on rigid covers; it is not a statement about the comparison of rigid
hypercovers with rigid covers, nor about any completion.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver

/-! ### Rows of Čech nerves of rigid covers -/

section cechRow

/-- The analytic point map of an isomorphism has global continuous sections. -/
theorem hasLocalSections_Pt_map_of_isIso {P Q : Scheme.{0}} {sP : P ⟶ SpecC} {sQ : Q ⟶ SpecC}
    (g : P ⟶ Q) [IsIso g] (h : g ≫ sQ = sP) : AnRow.HasLocalSections (Pt.map sP g h) := by
  intro b
  have h' : inv g ≫ sP = sQ := by rw [← h, IsIso.inv_hom_id_assoc]
  refine ⟨Set.univ, isOpen_univ, trivial,
    ⟨fun u => Pt.map sQ (inv g) h' u.1, (continuous_Pt_map _ _ _ _).comp continuous_subtype_val⟩,
    fun u => ?_⟩
  apply Subtype.ext
  change (u.1.1 ≫ inv g) ≫ g = u.1.1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable {Z : Scheme.{0}} (sZ : Z ⟶ SpecC) (A : RigidCover ℂ Z)

/-- Degree `0` of the Čech nerve is the total space of the cover. -/
def cechZeroIso : ((cechOver (Arrow.mk A.totalMap)).obj (op ⦋0⦌)).left ≅ A.total where
  hom := WidePullback.π (fun _ : Fin 1 => A.totalMap) 0
  inv := WidePullback.lift A.totalMap (fun _ => 𝟙 A.total) (fun _ => Category.id_comp _)
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro i
      obtain rfl := Subsingleton.elim i 0
      erw [Category.assoc, WidePullback.lift_π, Category.comp_id]
    · erw [Category.assoc, WidePullback.lift_base, Category.id_comp, WidePullback.π_arrow]
      rfl
  inv_hom_id := WidePullback.lift_π _ _ _ _ _

lemma cechZeroIso_hom :
    (cechZeroIso A).hom ≫ A.totalMap = ((cechOver (Arrow.mk A.totalMap)).obj (op ⦋0⦌)).hom := by
  change WidePullback.π (fun _ : Fin 1 => A.totalMap) 0 ≫ A.totalMap = WidePullback.base _
  exact WidePullback.π_arrow _ 0

/-- **The analytic Čech row of a rigid cover of a complex scheme is a hypercovering by local
sections.** -/
theorem isHypercover_cechRow :
    AnRow.IsHypercover (AnRow.rowEps sZ (cechOver (Arrow.mk A.totalMap))) where
  base t := by
    obtain ⟨U, hU, ht, σ, hσ⟩ := AnRow.hasLocalSections_of_total sZ A (cechZeroIso A) _
      (cechZeroIso_hom A) _ rfl t
    exact ⟨U, hU, ht, σ, fun u => hσ u⟩
  step r w := by
    let W := cechOver (Arrow.mk A.totalMap)
    have h := hasLocalSections_Pt_map_of_isIso (matchingHom W r) (AnRow.matchingHom_str sZ W r)
    have hμ := h.homeo_comp (AnRow.matchPtHomeo sZ W r)
    have heq : (AnRow.matchPtHomeo sZ W r) ∘
        Pt.map _ (matchingHom W r) (AnRow.matchingHom_str sZ W r) = AnRow.μY (AnRow.rowEps sZ W) r :=
      funext fun y => AnRow.matchPtHomeo_matchingHom sZ W r y
    rw [heq] at hμ
    exact hμ w

end cechRow

/-! ### The rows of the singular Čech middle object -/

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- The `n`-th analytic row of the lifted Čech object of `U`, augmented to `X_n^{an}`. -/
def cechRowAug (U : SimplicialRigidCover ℂ (Xs X)) (n : SimplexCategoryᵒᵖ) :
    (cechOverF.obj U).obj n ⋙ ptFunctor ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (ptFunctor.obj (X.obj n)) :=
  rowAugOf ptFunctor ((augOver _ (cechAug U)).app n)

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- The row is literally the row `AnRow.rowEps` of the Čech nerve of the degree-`n` total cover. -/
theorem cechRowAug_eq (U : SimplicialRigidCover ℂ (Xs X)) (n : SimplexCategoryᵒᵖ) :
    cechRowAug X U n = AnRow.rowEps (X.obj n).hom (cechOver (Arrow.mk (U.cover n.unop).totalMap)) :=
  rfl

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **Every analytic Čech row is a hypercovering by local sections.** -/
theorem isHypercover_cechRowAug (U : SimplicialRigidCover ℂ (Xs X)) (n : SimplexCategoryᵒᵖ) :
    Cosk.IsHypercover (cechRowAug X U n) :=
  isHypercover_of_anRow _ (isHypercover_cechRow (X.obj n).hom (U.cover n.unop))

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **Analytic descent for the singular Čech middle object**: `τc : S_c(U) ⟶ diag Sing (X^{an})`
is a weak equivalence for every simplicial rigid cover `U`. -/
theorem analyticCechDescentWE (U : SimplicialRigidCover ℂ (Xs X)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((analyticτc ℂ X).app U) :=
  isWeak_tripleF_map_of_rows ptFunctor _ fun n =>
    isWeak_row_of_singAug ptFunctor _ (HyperDescent.isWeak_singAug_hypercover
      (isHypercover_cechRowAug X U n))

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **The singular Čech augmentation `singCechAug` is a weak equivalence** at every simplicial rigid
cover. -/
theorem isWeak_singCechAug (U : SimplicialRigidCover ℂ (X ⋙ Over.forget SpecC)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((SimplicialRigidCover.singCechAug (Ω := ℂ) (Xo := X)).app U) :=
  analyticCechDescentWE X U

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
