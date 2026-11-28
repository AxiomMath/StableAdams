module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.Boundary
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.Connective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable connectivity of the actual rigid zero section

The literal zero inclusion and projection induce a stable retraction. Negative
degree vanishing passes from a special ambient Γ-space to its zero section.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.FreeSequentialSpectra
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
variable {G G' : GradedGamma.{u}} (X : RigS G) (Y : RigS G')

/-- The stable map of the actual zero-section inclusion. -/
def stableZeroIncl (q : ℤ) :
    X.zeroGamma.nabla.stableHomotopyGroup q ⟶ G.E.nabla.stableHomotopyGroup q :=
  stableHomotopyGroupMap (nablaFunctor.map X.zeroIncl) q

/-- The stable map of the actual zero-section projection. -/
def stableZeroProj (q : ℤ) :
    G.E.nabla.stableHomotopyGroup q ⟶ X.zeroGamma.nabla.stableHomotopyGroup q :=
  stableHomotopyGroupMap (nablaFunctor.map X.zeroProj) q

/-- The actual stable projection is a left inverse of the actual stable inclusion. -/
theorem stableZeroIncl_proj (q : ℤ) :
    stableZeroIncl X q ≫ stableZeroProj X q = 𝟙 _ := by
  change stableHomotopyGroupMap (nablaFunctor.map X.zeroIncl) q ≫
    stableHomotopyGroupMap (nablaFunctor.map X.zeroProj) q = _
  rw [← stableHomotopyGroupMap_comp, ← Functor.map_comp, X.zeroIncl_zeroProj,
    nablaFunctor.map_id X.zeroGamma, stableHomotopyGroupMap_id]
  rfl

/-- No stable class is lost on including the actual zero section. -/
theorem stableZeroIncl_injective (q : ℤ) : Function.Injective (stableZeroIncl X q) := by
  intro a b hab
  have h := congrArg (fun z => stableZeroProj X q z) hab
  have hr := stableZeroIncl_proj X q
  have ha := ConcreteCategory.congr_hom hr a
  have hb := ConcreteCategory.congr_hom hr b
  exact ha.symm.trans (h.trans hb)

/-- Negative stable groups of the literal zero section vanish when the ambient Γ-space is special. -/
theorem zero_nabla_stable_neg_subsingleton (hG : G.E.IsSpecial) (q : ℤ) (hq : q < 0) :
    Subsingleton (X.zeroGamma.nabla.stableHomotopyGroup q) := by
  have h : Subsingleton (G.E.nabla.stableHomotopyGroup q) :=
    StableAdams.SegalSphereSpectrum.nabla_stable_neg_subsingleton G.E hG q hq
  exact ⟨fun a b => stableZeroIncl_injective X q (@Subsingleton.elim _ h _ _)⟩

/-- The literal nonpositive cylinder group is the actual difference cokernel of its zero section. -/
def zeroCylinderCokernelEquiv (hG : G.E.IsSpecial)
    (f : X.zeroGamma ⟶ X.zeroGamma) (q : ℤ) (hq : q ≤ 0) :
    X.zeroGamma.nabla.stableHomotopyGroup q ⧸
        (stableDifference X.zeroGamma.nabla (nablaFunctor.map f) q).range ≃+
      (parallelCylinder (𝟙 X.zeroGamma.nabla) (nablaFunctor.map f)).stableHomotopyGroup q := by
  letI := zero_nabla_stable_neg_subsingleton X hG (q - 1) (by omega)
  exact cylinderFullCokernelEquiv _ _ _ (fun _ _ _ => Subsingleton.elim _ _)

/-- The whole-cylinder cokernel equivalence is the literal base map on representatives. -/
theorem zeroCylinderCokernelEquiv_mk (hG : G.E.IsSpecial)
    (f : X.zeroGamma ⟶ X.zeroGamma) (q : ℤ) (hq : q ≤ 0)
    (a : X.zeroGamma.nabla.stableHomotopyGroup q) :
    zeroCylinderCokernelEquiv X hG f q hq
      (QuotientAddGroup.mk' (stableDifference X.zeroGamma.nabla (nablaFunctor.map f) q).range a) =
        stableHomotopyGroupMap (base (𝟙 X.zeroGamma.nabla) (nablaFunctor.map f)) q a := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
