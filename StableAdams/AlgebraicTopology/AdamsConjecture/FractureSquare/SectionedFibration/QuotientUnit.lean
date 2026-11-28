module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.QuotientComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localization unit on the retractive quotients

Write `F = 𝒫_p ∘ SR` and `η : 𝟭 ⟶ F` for the actual unit (the realization–singular unit followed by
`varthetaNat p`). For `(d, I, U)`:

* `ηFS`: the unit as a natural transformation;
* **`rQuotUnit`**: the map of retractive quotients `Q_{I,U}(A) ⟶ Q_{I,U}(componentwisePLocalization A)` induced by `η` on `E_U` and on
  `B` (descent on the actual collapse union, simplex by simplex: the zero section and every collapsed piece);
  `quotMap_rQuotUnit`, `quotSec_rQuotUnit`;
* **`rQuotUnit_cmp`**: `rQuotUnit ≫ plQuotCmp = η_{Q(A)}`, i.e. the comparison `plQuotCmp` factors the unit of the quotient.
-/

open CategoryTheory Limits StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

universe u

variable (p : ℕ) [Fact p.Prime]

/-- The unit `𝟭 ⟶ 𝒫_p ∘ SR`. -/
def ηFS : 𝟭 SSet.{u} ⟶ FS p where
  app K := sSetTopAdj.unit.app K ≫ (varthetaNat p).app (SR.obj K)
  naturality X Y f := by
    have h1 := sSetTopAdj.unit.naturality f
    have h2 := (varthetaNat p).naturality (SR.map f)
    simp only [Functor.id_map, Functor.comp_map] at h1 h2 ⊢
    rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

theorem ηFS_nat {X Y : SSet.{u}} (f : X ⟶ Y) : f ≫ (ηFS p).app Y = (ηFS p).app X ≫ (FS p).map f :=
  (ηFS p).naturality f

variable (A : RigSObj.{u}) {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)

theorem unit_zsec_eq : rzsec A.X I U ≫ (ηFS p).app _ ≫ rQuotMap (componentwisePLocalization p A).X d I U =
    (rzsec A.X I U ≫ rretr A.X I U) ≫ (ηFS p).app _ ≫ rQuotSec (componentwisePLocalization p A).X d I U :=
  ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rQuotMap (componentwisePLocalization p A).X d I U)
    (ηFS_nat p (rzsec A.X I U))).trans ((Category.assoc _ _ _).trans
      (congrArg ((ηFS p).app _ ≫ ·) (rzsec_quotMap (componentwisePLocalization p A).X d I U))))).trans
    ((congrArg (· ≫ (ηFS p).app _ ≫ rQuotSec (componentwisePLocalization p A).X d I U) (rzsec_rretr A.X I U)).trans
      (Category.id_comp _)).symm

theorem unit_incl_eq {T : RS m} (hT : T ∈ rCollapse d I U) :
    (A.X.sec m I).map (incl hT.1.1) ≫ (ηFS p).app _ ≫ rQuotMap (componentwisePLocalization p A).X d I U =
      ((A.X.sec m I).map (incl hT.1.1) ≫ rretr A.X I U) ≫ (ηFS p).app _ ≫ rQuotSec (componentwisePLocalization p A).X d I U := by
  have lhs : (A.X.sec m I).map (incl hT.1.1) ≫ (ηFS p).app _ ≫ rQuotMap (componentwisePLocalization p A).X d I U =
      (ηFS p).app _ ≫ (FS p).map ((A.X.sec m I).map (incl hT.1.1)) ≫ (FS p).map (rretr A.X I U) ≫
        rQuotSec (componentwisePLocalization p A).X d I U :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rQuotMap (componentwisePLocalization p A).X d I U)
      (ηFS_nat p ((A.X.sec m I).map (incl hT.1.1)))).trans ((Category.assoc _ _ _).trans
        (congrArg ((ηFS p).app _ ≫ ·) (incl_quotMap (componentwisePLocalization p A) d I U hT))))
  have rhs : ((A.X.sec m I).map (incl hT.1.1) ≫ rretr A.X I U) ≫ (ηFS p).app _ ≫ rQuotSec (componentwisePLocalization p A).X d I U =
      (ηFS p).app _ ≫ (FS p).map ((A.X.sec m I).map (incl hT.1.1)) ≫ (FS p).map (rretr A.X I U) ≫
        rQuotSec (componentwisePLocalization p A).X d I U :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rQuotSec (componentwisePLocalization p A).X d I U)
      (ηFS_nat p ((A.X.sec m I).map (incl hT.1.1) ≫ rretr A.X I U))).trans ((Category.assoc _ _ _).trans
        (congrArg ((ηFS p).app _ ≫ ·) ((congrArg (· ≫ rQuotSec (componentwisePLocalization p A).X d I U)
          ((FS p).map_comp _ _)).trans (Category.assoc _ _ _)))))
  exact lhs.trans rhs.symm

theorem rQuotUnit_w : (rUnion A.X d I U).ι ≫ (ηFS p).app _ ≫ rQuotMap (componentwisePLocalization p A).X d I U =
    rUnionRetr A.X d I U ≫ (ηFS p).app _ ≫ rQuotSec (componentwisePLocalization p A).X d I U := by
  ext k ⟨x, hx⟩
  change x ∈ (SSet.Subcomplex.range (rzsec A.X I U)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U},
      SSet.Subcomplex.range ((A.X.sec m I).map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  rcases hx with ⟨b, rfl⟩ | ⟨⟨T, hT⟩, y, rfl⟩
  · exact congrArg (fun φ => φ.app k b) (unit_zsec_eq p A d I U)
  · exact congrArg (fun φ => φ.app k y) (unit_incl_eq p A d I U hT)

/-- **The unit on the retractive quotients** `Q(A) ⟶ Q(componentwisePLocalization A)`. -/
def rQuotUnit : rQuot A.X d I U ⟶ rQuot (componentwisePLocalization p A).X d I U :=
  pushout.desc ((ηFS p).app _ ≫ rQuotMap (componentwisePLocalization p A).X d I U) ((ηFS p).app _ ≫ rQuotSec (componentwisePLocalization p A).X d I U)
    (rQuotUnit_w p A d I U)

theorem quotMap_rQuotUnit :
    rQuotMap A.X d I U ≫ rQuotUnit p A d I U = (ηFS p).app _ ≫ rQuotMap (componentwisePLocalization p A).X d I U :=
  pushout.inl_desc _ _ _

theorem quotSec_rQuotUnit :
    rQuotSec A.X d I U ≫ rQuotUnit p A d I U = (ηFS p).app _ ≫ rQuotSec (componentwisePLocalization p A).X d I U :=
  pushout.inr_desc _ _ _

/-- **The comparison factors the unit of the quotient**: `rQuotUnit ≫ plQuotCmp = η_{Q(A)}`. -/
theorem rQuotUnit_cmp : rQuotUnit p A d I U ≫ plQuotCmp p A d I U = (ηFS p).app (rQuot A.X d I U) := by
  refine pushout.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ plQuotCmp p A d I U) (quotMap_rQuotUnit p A d I U)).trans
      ((Category.assoc _ _ _).trans ((congrArg ((ηFS p).app _ ≫ ·) (plQuotMap_cmp p A d I U)).trans
        (ηFS_nat p (rQuotMap A.X d I U)).symm)))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ plQuotCmp p A d I U) (quotSec_rQuotUnit p A d I U)).trans
      ((Category.assoc _ _ _).trans ((congrArg ((ηFS p).app _ ≫ ·) (plQuotSec_cmp p A d I U)).trans
        (ηFS_nat p (rQuotSec A.X d I U)).symm)))

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
