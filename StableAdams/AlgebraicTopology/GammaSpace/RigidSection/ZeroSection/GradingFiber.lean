module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Grading fibres of literal zero sections

Each grading fibre of the zero Γ-space is the actual rigid zero section.
The identification intertwines the section maps of every rigid morphism.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
variable {G : GradedGamma.{u}} (X : RigS G)

/-- Include a rigid zero section in the grading fibre of the literal zero Γ-space. -/
def zeroSectionFiberIncl (n : ℕ) (I : Vec n) :
    (X.sec n I).obj (zeroRS n) ⟶ X.zeroGraded.fiber n I where
  app K := TypeCat.ofHom fun z =>
    ⟨⟨((X.emb n I (zeroRS n)).app K z).val, ⟨I, z, rfl⟩⟩,
      ((X.emb n I (zeroRS n)).app K z).property⟩
  naturality K L θ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change ((X.emb n I (zeroRS n)).app L
      (((X.sec n I).obj (zeroRS n)).map θ z)).val =
      ((G.E.obj.obj (FinPt.of n)).map θ)
        (((X.emb n I (zeroRS n)).app K z).val)
    exact congrArg Subtype.val
      (NatTrans.naturality_apply (X.emb n I (zeroRS n)) θ z)

/-- Project a zero Γ-space fibre back to the actual rigid zero section. -/
def zeroSectionFiberProj (n : ℕ) (I : Vec n) :
    X.zeroGraded.fiber n I ⟶ (X.sec n I).obj (zeroRS n) :=
  X.zeroInclGraded.fiberMap n I ≫ X.proj n I (zeroRS n)

/-- A grading fibre of the literal zero Γ-space is the rigid zero section itself. -/
def zeroSectionFiberIso (n : ℕ) (I : Vec n) :
    (X.sec n I).obj (zeroRS n) ≅ X.zeroGraded.fiber n I where
  hom := zeroSectionFiberIncl X n I
  inv := zeroSectionFiberProj X n I
  hom_inv_id := by
    have he : zeroSectionFiberIncl X n I ≫ X.zeroInclGraded.fiberMap n I =
        X.emb n I (zeroRS n) := rfl
    change zeroSectionFiberIncl X n I ≫
      (X.zeroInclGraded.fiberMap n I ≫ X.proj n I (zeroRS n)) = _
    rw [← Category.assoc, he, X.emb_proj]
  inv_hom_id := by
    apply NatTrans.ext
    funext K
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change ((X.emb n I (zeroRS n)).app K
      ((X.proj n I (zeroRS n)).app K ⟨z.val.val, z.property⟩)).val = z.val.val
    have hp := X.zeroProjVal_fiber n I K ⟨z.val.val, z.property⟩
    exact hp.symm.trans (X.zeroProjVal_of_inZero n K z.val.property)

/-- The fibre identification respects the actual zero-section map of a rigid morphism. -/
theorem zeroSectionFiberIso_natural {G' : GradedGamma.{u}} {Y : RigS G'}
    (h : RigSHom X Y) (n : ℕ) (I : Vec n) :
    (zeroSectionFiberIso X n I).hom ≫ (RigSHom.zeroNatGraded h).fiberMap n I =
      h.φ n I (zeroRS n) ≫ (zeroSectionFiberIso Y n I).hom := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  apply Subtype.ext
  exact (congrArg Subtype.val (RigS.appEq (h.φ_emb n I (zeroRS n)) K z)).symm

/-- Sectionwise rigid equivalences induce weak equivalences of actual zero grading fibres. -/
theorem zeroNatGraded_fiberWeak {A B : RigSObj.{u}} (h : A ⟶ B)
    (hh : RigSObj.IsEquiv h) (n : ℕ) (I : Vec n) :
    SSetW.IsWeakEquivalence ((RigSHom.zeroNatGraded h).fiberMap n I) := by
  apply SSetW.IsWeakEquivalence.of_comp_right
    (SSetW.isWeakEquivalence_of_isIso (zeroSectionFiberIso A.X n I).hom)
  rw [zeroSectionFiberIso_natural]
  exact (hh n I (zeroRS n)).comp (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
