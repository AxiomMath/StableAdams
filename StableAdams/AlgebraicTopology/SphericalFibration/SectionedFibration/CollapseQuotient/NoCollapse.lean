module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.HomotopyCartesian
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clause (3) when nothing beyond the zero section is collapsed

Suppose every collapsed piece `T ∈ rCollapse d I U` lies inside the zero section (`NoCollapse d I U`; e.g. no
nonzero coordinate of `U` is sent to the base point and no fat-wedge piece has image `0`). Then:

* `mem_range_zsec`: the actual collapse union `rUnion` is the image of the zero section;
* **`isIso_rUnionRetr`**, **`isIso_rQuotMap`**: the gluing map `L ⟶ B` is an isomorphism, hence the quotient map
  `E_U ⟶ Q_{I,U}` is an isomorphism (pushout along an isomorphism);
* **`clause3HC_iff_lift`**: clause (3) is the homotopy-cartesianness of the square of the structural lift
  `d^E : E_U ⟶ E^{d_I U}_{dI}` over `d^B`.
-/

open CategoryTheory Limits StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
 StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)

/-- Every collapsed piece lies in the zero section. -/
def NoCollapse : Prop := ∀ T ∈ rCollapse d I U, T.carrier ⊆ (zeroRS m).carrier

section Generic

variable {G : GradedGamma.{u}} (X : RigS G)

theorem mem_range_zsec (h : NoCollapse d I U) {k : SimplexCategoryᵒᵖ} {x : ((X.sec m I).obj U).obj k}
    (hx : x ∈ (rUnion X d I U).obj k) : ∃ b, (rzsec X I U).app k b = x := by
  change x ∈ (SSet.Subcomplex.range (rzsec X I U)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U},
      SSet.Subcomplex.range ((X.sec m I).map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  rcases hx with ⟨b, rfl⟩ | ⟨⟨T, hT⟩, y, rfl⟩
  · exact ⟨b, rfl⟩
  · refine ⟨((X.sec m I).map (incl (h T hT))).app k y, ?_⟩
    have e : (X.sec m I).map (incl (h T hT)) ≫ rzsec X I U = (X.sec m I).map (incl hT.1.1) := by
      rw [← Functor.map_comp]; exact congrArg _ (RigidSubset.hom_ext (Finset.inter_eq_left.2 (h T hT)))
    exact congrArg (fun φ => φ.app k y) e

/-- The zero section into the collapse union. -/
abbrev zsecU : (X.sec m I).obj (zeroRS m) ⟶ (rUnion X d I U : SSet.{u}) :=
  SSet.Subcomplex.lift (rzsec X I U) (le_rUnion_zsec X d I U)

theorem isIso_rUnionRetr (h : NoCollapse d I U) : IsIso (rUnionRetr X d I U) := by
  refine ⟨zsecU d I U X, ?_, ?_⟩
  · ext k ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := mem_range_zsec d I U X h hx
    apply Subtype.ext
    change (rzsec X I U).app k ((rretr X I U).app k ((rzsec X I U).app k b)) = (rzsec X I U).app k b
    exact congrArg ((rzsec X I U).app k) (congrArg (fun φ => φ.app k b) (rzsec_rretr X I U))
  · change rzsec X I U ≫ rretr X I U = 𝟙 _
    exact rzsec_rretr X I U

theorem isIso_rQuotMap (h : NoCollapse d I U) : IsIso (rQuotMap X d I U) := by
  have := isIso_rUnionRetr d I U X h
  exact pushout_inl_iso_of_right_iso _ _

/-- **Clause (3) without collapse is the square of the structural lift.** -/
theorem clause3HC_iff_lift (h : NoCollapse d I U) :
    Clause3HC X d I U ↔
      StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact (tgtRetr X d I U) (X.lift d I (zeroRS m))
        (X.lift d I U) (rretr X I U) (lift_tgtRetr X d I U) := by
  have := isIso_rQuotMap d I U X h
  refine (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence (tgtRetr X d I U)
    (X.lift d I (zeroRS m)) (X.lift d I U) (rretr X I U) (lift_tgtRetr X d I U) (tgtRetr X d I U)
    (X.lift d I (zeroRS m)) (pd X d I U) (rQuotProj X d I U) (pd_proj X d I U) (𝟙 _) (𝟙 _) (𝟙 _)
    (rQuotMap X d I U) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (quotMap_pd X d I U).symm)
    ((Category.comp_id _).trans (rQuotMap_proj X d I U).symm) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)).symm

end Generic

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
