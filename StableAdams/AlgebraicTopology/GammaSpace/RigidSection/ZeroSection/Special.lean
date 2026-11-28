module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of the literal rigid zero section

The zero-section Segal maps are retracts of the ambient Segal maps, using
both natural zero inclusion and projection. This supplies specialness for
the actual zero Γ-space, not just vanishing of its negative stable groups.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Specialness passes to a Γ-space retract via the actual natural inclusion and projection. -/
theorem isSpecial_of_gamma_retraction {A B : GammaSpace.{u}}
    (i : A ⟶ B) (r : B ⟶ A) (hir : i ≫ r = 𝟙 A) (hB : B.IsSpecial) :
    A.IsSpecial := by
  let j (n : ℕ) := PtSSet.toSSet.map (i.hom.app (FinPt.of n))
  let s (n : ℕ) := PtSSet.toSSet.map (r.hom.app (FinPt.of n))
  have hjs (n : ℕ) : j n ≫ s n = 𝟙 _ := by
    change PtSSet.toSSet.map (i.hom.app _) ≫ PtSSet.toSSet.map (r.hom.app _) = _
    rw [← Functor.map_comp]
    have h := NatTrans.congr_app (congrArg (fun f : A ⟶ A => f.hom) hir) (FinPt.of n)
    simpa using congrArg PtSSet.toSSet.map h
  intro n
  let ra : RetractArrow (A.segalMap n) (B.segalMap n) :=
    { i := Arrow.homMk (j n) (powMap (j 1) n) (GammaSpace.segalMap_naturality i.hom n).symm
      r := Arrow.homMk (s n) (powMap (s 1) n) (GammaSpace.segalMap_naturality r.hom n).symm
      retract := by
        apply Arrow.hom_ext
        · exact hjs n
        · apply NatTrans.ext
          funext K
          apply ConcreteCategory.hom_ext
          intro x
          funext a
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (hjs 1) K) (x a) }
  exact MorphismProperty.of_retract (P := SSetW.weakEquivalences) ra (hB n)

/-- The actual zero-section Γ-space is special whenever its ambient Γ-space is special. -/
theorem zero_isSpecial {G : GradedGamma.{u}} (X : RigS G) (hG : G.E.IsSpecial) :
    X.zeroGamma.IsSpecial :=
  isSpecial_of_gamma_retraction X.zeroIncl X.zeroProj X.zeroIncl_zeroProj hG

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
