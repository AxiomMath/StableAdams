module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.RankEndomorphism
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.RankCoordinates
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.RankZeroExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The original Adams operation on reduced integral rank

The actual sectioned Adams map restricts to the original integral-rank kernel.
Its reduced fixed subgroup is the remaining degree-zero obstruction in the
original positive-cylinder extension.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalIntegralGrading SegalIntegerRank SegalInterval SegalRankSplitting

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
local notation "B₀" => GradedGamma.E (base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "s₀" => (stableHomotopyGroupMap (GammaSpace.nablaMap f₀) 0).hom
local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃
local notation "F₀" => fixedStableZero R₀ (GammaSpace.nablaMap f₀)

/-- The actual original Adams stable map on its invariant integral-rank kernel. -/
def segalOriginalReducedAdams : (r₀).ker →+ (r₀).ker :=
  reducedEndomorphism r₀ s₀ (segalOriginalRank_adams p E eP eS eE e₁ e₃)
local notation "sr" => segalOriginalReducedAdams p E eP eS eE e₁ e₃
local notation "Fr" => (sr).eqLocus (AddMonoidHom.id (r₀).ker)

/-- The reduced Adams action uses the literal original stable map. -/
theorem segalOriginalReducedAdams_val (a : (r₀).ker) :
    (sr a).val = stableHomotopyGroupMap (GammaSpace.nablaMap f₀) 0 a.val := rfl

/-- Integral rank restricted to actual original Adams-fixed stable classes. -/
def segalOriginalFixedRank : F₀ →+ ℤ := (r₀).comp (F₀).subtype
local notation "rf" => segalOriginalFixedRank p E eP eS eE e₁ e₃

/-- The identity-span fixed rank is the original rank restricted to fixed classes. -/
theorem segalOriginalFixedRank_identity :
    segalRankOneFixedRank f₀ (segalOriginalIntegerGrade p E eP eS eE e₁ e₃) = rf := rfl

/-- Rank-zero fixed classes and fixed classes of the reduced Adams action are the same. -/
def segalOriginalFixedRankZeroEquiv : (rf).ker ≃+ Fr where
  toFun a := ⟨⟨a.val.val, a.property⟩, Subtype.ext a.val.property⟩
  invFun a := ⟨⟨a.val.val, congrArg Subtype.val a.property⟩, a.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The fixed-rank comparison keeps the literal underlying original stable class. -/
theorem segalOriginalFixedRankZeroEquiv_val (a : (rf).ker) :
    (segalOriginalFixedRankZeroEquiv p E eP eS eE e₁ e₃ a).val.val = a.val.val := rfl

/-- No reduced fixed classes is exactly injectivity of the actual reduced Adams difference. -/
theorem segalOriginalReducedAdams_fixed_subsingleton_iff :
    Subsingleton Fr ↔ Function.Injective (AddMonoidHom.id (r₀).ker - sr) := by
  constructor
  · intro hs
    let := hs
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    change a - sr a = 0 at ha
    have hf : sr a = a := (sub_eq_zero.mp ha).symm
    exact congrArg Subtype.val (Subsingleton.elim (⟨a, hf⟩ : Fr) 0)
  · intro hi
    refine ⟨fun a b => Subtype.ext (hi ?_)⟩
    have hz (c : Fr) : (AddMonoidHom.id (r₀).ker - sr) c.val = 0 := by
      change c.val - sr c.val = 0
      have hc : sr c.val = c.val := c.property
      rw [hc, sub_self]
    exact (hz a).trans (hz b).symm

/-- The original cylinder rank-zero obstruction retains degree one and reduced fixed degree zero. -/
theorem segalOriginalCylinderRankZero_subsingleton_iff :
    Subsingleton
      (segalRankOneCylinderRank f₀
        (segalOriginalIntegerGrade p E eP eS eE e₁ e₃)).ker ↔
      Function.Surjective (stableDifference R₀ (GammaSpace.nablaMap f₀) 1) ∧
        Function.Injective (AddMonoidHom.id (r₀).ker - sr) := by
  rw [segalRankOneRankZero_subsingleton_iff, segalOriginalFixedRank_identity]
  have he : Subsingleton (rf).ker ↔ Subsingleton Fr := by
    let e := segalOriginalFixedRankZeroEquiv p E eP eS eE e₁ e₃
    constructor
    · intro hs
      let := hs
      exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
    · intro hs
      let := hs
      exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  rw [he, segalOriginalReducedAdams_fixed_subsingleton_iff]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
