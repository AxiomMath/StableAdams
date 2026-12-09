module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.HomotopyCartesian
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clause (3) of the componentwise `p`-localization: the quotient comparison

Write `F = 𝒫_p ∘ SR` (`SR = Sing |·|`), so that the sections and structure maps of `componentwisePLocalization p A` are literally the
`F`-images of those of `A`. For `(d, I, U)`:

* **`plQuotCmp`**: the comparison `Q_{I,U}(componentwisePLocalization A) ⟶ F (Q_{I,U}(A))` from the retractive rigid quotient of `componentwisePLocalization A`
  (the pushout of the collapse union of `F E_U`) to the `F`-image of the quotient of `A`; it is induced by
  `F(q)` and `F(s)` (the collapse union of `F E_U` is covered by `F` of the zero section and the `F`-images of the
  collapsed pieces, on each of which the two composites agree);
* `plQuotMap_cmp`, `plQuotSec_cmp`, **`plQuotCmp_pd`**, **`plQuotCmp_proj`**: it carries `p d^E` and the projection of
  `componentwisePLocalization A` to the `F`-images of those of `A`;
* **`clause3HC_componentwisePLocalization_iff_of_weq`**: if the comparison is a weak equivalence, clause (3) of `componentwisePLocalization A` holds iff the
  `F`-image of the clause (3) square of `A` is homotopy cartesian. The weakness of `plQuotCmp` (that `F` carries the
  collapse pushout to a homotopy pushout) is kept as an explicit hypothesis here.
-/

open CategoryTheory Limits StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- `F = 𝒫_p ∘ Sing |·|`. -/
abbrev FS (p : ℕ) [Fact p.Prime] : SSet.{u} ⥤ SSet.{u} := SR ⋙ pUFunctor p

variable (p : ℕ) [Fact p.Prime] (A : RigSObj.{u}) {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
  (I : Vec m) (U : RS m)

/-- The collapse union of `A` is glued to the base in its quotient. -/
theorem incl_quotMap {T : RS m} (hT : T ∈ rCollapse d I U) :
    (A.X.sec m I).map (incl hT.1.1) ≫ rQuotMap A.X d I U =
      (A.X.sec m I).map (incl hT.1.1) ≫ rretr A.X I U ≫ rQuotSec A.X d I U := by
  have hle : SSet.Subcomplex.range ((A.X.sec m I).map (incl hT.1.1)) ≤ rUnion A.X d I U :=
    le_trans (le_iSup (fun T : {T : RS m // T ∈ rCollapse d I U} =>
      SSet.Subcomplex.range ((A.X.sec m I).map (incl T.2.1.1))) ⟨T, hT⟩) le_sup_right
  have h : (A.X.sec m I).map (incl hT.1.1) =
      SSet.Subcomplex.lift ((A.X.sec m I).map (incl hT.1.1)) hle ≫ (rUnion A.X d I U).ι := rfl
  rw [h, Category.assoc, pushout.condition, Category.assoc, Category.assoc]

/-- The two `F`-images agree on the collapse union of `componentwisePLocalization A`. -/
theorem plQuot_w : (rUnion (componentwisePLocalization p A).X d I U).ι ≫ (FS p).map (rQuotMap A.X d I U) =
    rUnionRetr (componentwisePLocalization p A).X d I U ≫ (FS p).map (rQuotSec A.X d I U) := by
  ext k ⟨x, hx⟩
  change x ∈ (SSet.Subcomplex.range (rzsec (componentwisePLocalization p A).X I U)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U},
      SSet.Subcomplex.range (((componentwisePLocalization p A).X.sec m I).map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  change ((FS p).map (rQuotMap A.X d I U)).app k x =
    ((FS p).map (rQuotSec A.X d I U)).app k ((rretr (componentwisePLocalization p A).X I U).app k x)
  rcases hx with ⟨b, rfl⟩ | ⟨⟨T, hT⟩, y, rfl⟩
  · have h1 : rzsec (componentwisePLocalization p A).X I U ≫ (FS p).map (rQuotMap A.X d I U) = (FS p).map (rQuotSec A.X d I U) := by
      change (FS p).map (rzsec A.X I U) ≫ _ = _
      exact ((FS p).map_comp (rzsec A.X I U) (rQuotMap A.X d I U)).symm.trans
        (congrArg (FS p).map (rzsec_quotMap A.X d I U))
    have h2 : rzsec (componentwisePLocalization p A).X I U ≫ rretr (componentwisePLocalization p A).X I U = 𝟙 _ := rzsec_rretr _ _ _
    rw [show (rretr (componentwisePLocalization p A).X I U).app k ((rzsec (componentwisePLocalization p A).X I U).app k b) = b from
      congrArg (fun φ => φ.app k b) h2]
    exact congrArg (fun φ => φ.app k b) h1
  · have h1 : ((componentwisePLocalization p A).X.sec m I).map (incl hT.1.1) ≫ (FS p).map (rQuotMap A.X d I U) =
        ((componentwisePLocalization p A).X.sec m I).map (incl hT.1.1) ≫ rretr (componentwisePLocalization p A).X I U ≫
          (FS p).map (rQuotSec A.X d I U) := by
      change (FS p).map ((A.X.sec m I).map (incl hT.1.1)) ≫ _ =
        (FS p).map ((A.X.sec m I).map (incl hT.1.1)) ≫ (FS p).map (rretr A.X I U) ≫ _
      exact (((FS p).map_comp _ _).symm.trans (congrArg (FS p).map (incl_quotMap A d I U hT))).trans
        (((FS p).map_comp _ _).trans (congrArg ((FS p).map ((A.X.sec m I).map (incl hT.1.1)) ≫ ·)
          ((FS p).map_comp _ _)))
    exact congrArg (fun φ => φ.app k y) h1

/-- **The quotient comparison** `Q_{I,U}(componentwisePLocalization A) ⟶ 𝒫_p SR (Q_{I,U}(A))`. -/
def plQuotCmp : rQuot (componentwisePLocalization p A).X d I U ⟶ (FS p).obj (rQuot A.X d I U) :=
  pushout.desc ((FS p).map (rQuotMap A.X d I U)) ((FS p).map (rQuotSec A.X d I U)) (plQuot_w p A d I U)

theorem plQuotMap_cmp :
    rQuotMap (componentwisePLocalization p A).X d I U ≫ plQuotCmp p A d I U = (FS p).map (rQuotMap A.X d I U) :=
  pushout.inl_desc _ _ _

theorem plQuotSec_cmp :
    rQuotSec (componentwisePLocalization p A).X d I U ≫ plQuotCmp p A d I U = (FS p).map (rQuotSec A.X d I U) :=
  pushout.inr_desc _ _ _

/-- **The comparison carries `p d^E` of `componentwisePLocalization A` to `F (p d^E)`.** -/
theorem plQuotCmp_pd : plQuotCmp p A d I U ≫ (FS p).map (pd A.X d I U) = pd (componentwisePLocalization p A).X d I U := by
  refine (pd_unique (componentwisePLocalization p A).X d I U _ ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (FS p).map (pd A.X d I U)) (plQuotMap_cmp p A d I U)).trans
    (((FS p).map_comp _ _).symm.trans (congrArg (FS p).map (quotMap_pd A.X d I U))))

/-- **The comparison carries the projection of `componentwisePLocalization A` to `F` of the projection.** -/
theorem plQuotCmp_proj :
    plQuotCmp p A d I U ≫ (FS p).map (rQuotProj A.X d I U) = rQuotProj (componentwisePLocalization p A).X d I U := by
  refine pushout.hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (FS p).map (rQuotProj A.X d I U))
      (plQuotMap_cmp p A d I U)).trans (((FS p).map_comp _ _).symm.trans
        (congrArg (FS p).map (rQuotMap_proj A.X d I U))))).trans (rQuotMap_proj (componentwisePLocalization p A).X d I U).symm
  · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (FS p).map (rQuotProj A.X d I U))
      (plQuotSec_cmp p A d I U)).trans (((FS p).map_comp _ _).symm.trans
        ((congrArg (FS p).map (rQuotSec_proj A.X d I U)).trans ((FS p).map_id _))))).trans
      (rQuotSec_proj (componentwisePLocalization p A).X d I U).symm

theorem FS_pd_proj : (FS p).map (pd A.X d I U) ≫ (FS p).map (tgtRetr A.X d I U) =
    (FS p).map (rQuotProj A.X d I U) ≫ (FS p).map (A.X.lift d I (zeroRS m)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, pd_proj]

/-- **Clause (3) of `componentwisePLocalization A` is the `F`-image of the clause (3) square of `A`, given the quotient comparison is
weak.** -/
theorem clause3HC_componentwisePLocalization_iff_of_weq (hcmp : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (plQuotCmp p A d I U)) :
    Clause3HC (componentwisePLocalization p A).X d I U ↔
      StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact ((FS p).map (tgtRetr A.X d I U))
        ((FS p).map (A.X.lift d I (zeroRS m))) ((FS p).map (pd A.X d I U)) ((FS p).map (rQuotProj A.X d I U))
        (FS_pd_proj p A d I U) :=
  StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _)
    (plQuotCmp p A d I U) rfl rfl ((Category.comp_id _).trans (plQuotCmp_pd p A d I U).symm)
    ((Category.comp_id _).trans (plQuotCmp_proj p A d I U).symm)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hcmp

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
