module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Special
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences of literal rigid zero sections

A sectionwise rigid equivalence gives a levelwise weak equivalence on the
ambient Γ-space and on its natural zero-section retract.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The ambient Γ-map of a sectionwise rigid equivalence is levelwise weak. -/
theorem rigHom_levelWeak {A B : RigSObj.{u}} (h : A ⟶ B)
    (hh : RigSObj.IsEquiv h) : GammaSpace.IsLevelWeakEquivalence h.base.f.hom := by
  apply StableAdams.ConnectiveComplexKTheory.MayGamma.GradedHom.level_weak
  intro n I
  apply SSetW.IsWeakEquivalence.of_comp_right
    (SSetW.isWeakEquivalence_of_isIso (A.X.emb n I (fullRS n)))
  rw [← h.φ_emb]
  exact (hh n I _).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- The actual zero-section map is levelwise weak, by the natural retract squares. -/
theorem zeroNat_levelWeak {A B : RigSObj.{u}} (h : A ⟶ B)
    (hh : RigSObj.IsEquiv h) :
    GammaSpace.IsLevelWeakEquivalence (RigSHom.zeroNat h).hom := by
  let levelMap {D E : GammaSpace.{u}} (f : D ⟶ E) (W : FinPt) :=
    PtSSet.toSSet.map (f.hom.app W)
  have levelMap_comp {D E F : GammaSpace.{u}} (f : D ⟶ E) (g : E ⟶ F) (W : FinPt) :
      levelMap (f ≫ g) W = levelMap f W ≫ levelMap g W := rfl
  have levelMap_id (D : GammaSpace.{u}) (W : FinPt) : levelMap (𝟙 D) W = 𝟙 _ := rfl
  intro W
  let ra : RetractArrow (levelMap (RigSHom.zeroNat h) W) (levelMap h.base.f W) :=
    { i := Arrow.homMk (levelMap A.X.zeroIncl W) (levelMap B.X.zeroIncl W)
        (by
          change levelMap A.X.zeroIncl W ≫ levelMap h.base.f W =
            levelMap (RigSHom.zeroNat h) W ≫ levelMap B.X.zeroIncl W
          rw [← levelMap_comp, ← levelMap_comp, RigSHom.zeroNat_incl])
      r := Arrow.homMk (levelMap A.X.zeroProj W) (levelMap B.X.zeroProj W)
        (by
          change levelMap A.X.zeroProj W ≫ levelMap (RigSHom.zeroNat h) W =
            levelMap h.base.f W ≫ levelMap B.X.zeroProj W
          rw [← levelMap_comp, ← levelMap_comp, RigSHom.zeroNat_proj])
      retract := by
        apply Arrow.hom_ext
        · change levelMap A.X.zeroIncl W ≫ levelMap A.X.zeroProj W = 𝟙 _
          rw [← levelMap_comp, A.X.zeroIncl_zeroProj, levelMap_id]
        · change levelMap B.X.zeroIncl W ≫ levelMap B.X.zeroProj W = 𝟙 _
          rw [← levelMap_comp, B.X.zeroIncl_zeroProj, levelMap_id] }
  exact MorphismProperty.of_retract (P := SSetW.weakEquivalences) ra
    (rigHom_levelWeak h hh W)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
