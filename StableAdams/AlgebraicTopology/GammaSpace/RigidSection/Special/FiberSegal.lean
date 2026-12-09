module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.FiberwiseSegal
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section
universe u

namespace StableAdams.RigidSectionFiberSegal

attribute [local instance] Classical.propDecidable

def summandRetraction {I : Type u} (X : I → SSet.{u}) (i : I)
    (b : (Δ[0] : SSet.{u}) ⟶ X i) : sigmaSSet X ⟶ X i := by
  classical
  exact (sigmaSSetIsColimit X).desc (Cofan.mk (X i) fun j =>
    if h : j = i then eqToHom (congrArg X h)
    else SSet.stdSimplex.isTerminalObj₀.from (X j) ≫ b)

theorem summandRetraction_ι {I : Type u} (X : I → SSet.{u}) (i : I)
    (b : (Δ[0] : SSet.{u}) ⟶ X i) (j : I) :
    sigmaSSetι X j ≫ summandRetraction X i b =
      (if h : j = i then eqToHom (congrArg X h)
       else SSet.stdSimplex.isTerminalObj₀.from (X j) ≫ b) := by
  classical
  exact (sigmaSSetIsColimit X).fac _ ⟨j⟩

theorem summand_weak_of_sigma {I : Type u} {X Y : I → SSet.{u}}
    (f : ∀ i, X i ⟶ Y i) (hf : SSetW.IsWeakEquivalence (sigmaSSetMap f))
    (i : I) (b : (Δ[0] : SSet.{u}) ⟶ X i) : SSetW.IsWeakEquivalence (f i) := by
  classical
  have hret : summandRetraction X i b ≫ f i =
      sigmaSSetMap f ≫ summandRetraction Y i (b ≫ f i) := by
    apply (sigmaSSetIsColimit X).hom_ext
    rintro ⟨j⟩
    change sigmaSSetι X j ≫ _ = sigmaSSetι X j ≫ _
    rw [← Category.assoc, summandRetraction_ι, ← Category.assoc,
      show sigmaSSetι X j ≫ sigmaSSetMap f = f j ≫ sigmaSSetι Y j from rfl,
      Category.assoc, summandRetraction_ι]
    by_cases h : j = i
    · subst j; simp
    · simp only [h, dite_false, Category.assoc]
      rw [← Category.assoc (f j)]
      congr 1
  let r : RetractArrow (f i) (sigmaSSetMap f) :=
    { i := Arrow.homMk (sigmaSSetι X i) (sigmaSSetι Y i) rfl
      r := Arrow.homMk (summandRetraction X i b)
        (summandRetraction Y i (b ≫ f i)) hret
      retract := by
        apply Arrow.hom_ext
        · exact (summandRetraction_ι X i b i).trans (by simp)
        · exact (summandRetraction_ι Y i (b ≫ f i) i).trans (by simp) }
  exact MorphismProperty.of_retract (P := SSetW.weakEquivalences) r hf

theorem fiberSegal_weak (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (n : ℕ) (I : Vec n) (v : (G.fiber n I) _⦋0⦌) :
    SSetW.IsWeakEquivalence (fiberSegal G n I) := by
  have h := hG n
  rw [segalMap_factor] at h
  have hσ : SSetW.IsWeakEquivalence
      (sigmaSSetMap (fun J : ULift.{u} (Vec n) => fiberSegal G n J.down)) :=
    SSetW.IsWeakEquivalence.of_comp_right
      (SSetW.isWeakEquivalence_of_isIso (gradedSigmaIso G n).hom)
      (SSetW.IsWeakEquivalence.of_comp_left
        (SSetW.isWeakEquivalence_of_isIso (segalReassemble G n)) h)
  exact summand_weak_of_sigma _ hσ (ULift.up I) (SSet.yonedaEquiv.symm v)

end StableAdams.RigidSectionFiberSegal
