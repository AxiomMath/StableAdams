module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseReplacement
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.ComponentClass
public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral coefficients for the grading of a Γ-space

The natural-number grading gives an actual map to the discrete integer Γ-space
at the same universe. Its spectrum map sends fibre vertices to their integer
coefficient vertices. This does not identify stable π₀ with the integers.

The coefficient-map construction generalizes the universe-zero construction
`StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap`; the grading map is reused from
`RigidReedyU`.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SuspensionSpectrumHomEquiv

noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegralGrading

section Coefficients
variable {M M' M'' : Type u} [AddCommMonoid M] [AddCommMonoid M']
  [AddCommMonoid M''] (φ : M →+ M')

/-- Apply an additive coefficient map to every coordinate. -/
def coefficientVec (X : FinPt) (a : MonoidGamma.Vec M X) : MonoidGamma.Vec M' X :=
  ⟨fun s => φ (a.1 s), by simp only [a.2, map_zero]⟩

/-- Additive coefficient maps commute with the actual sums over pointed fibres. -/
theorem coefficientVec_push {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec M X) :
    push f (coefficientVec φ X a) = coefficientVec φ Y (push f a) := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [push, coefficientVec, hs]
  · rw [push_apply_ne _ _ hs]
    change _ = φ ((push f a).1 s)
    rw [push_apply_ne _ _ hs, map_sum]
    rfl

/-- The same-universe map of discrete Γ-spaces induced by an additive map. -/
def coefficientGamma : gammaSpace M ⟶ gammaSpace M' where
  hom :=
    { app X :=
        { app _ := ⟨coefficientVec φ X, Subtype.ext (funext fun _ => map_zero φ)⟩
          naturality _ _ _ := Pointed.Hom.ext rfl }
      naturality _ _ f := NatTrans.ext (funext fun _ =>
        Pointed.Hom.ext (funext fun a => (coefficientVec_push φ f a).symm)) }

end Coefficients

/-- The natural-to-integer coefficient map, without lowering the universe. -/
def integerCast : ULift.{u} ℕ →+ ULift.{u} ℤ :=
  (AddEquiv.ulift (α := ℤ)).symm.toAddMonoidHom.comp
    ((Nat.castAddMonoidHom ℤ).comp (AddEquiv.ulift (α := ℕ)).toAddMonoidHom)

/-- The discrete integer Γ-space in universe `u`. -/
abbrev integerGamma : GammaSpace.{u} := gammaSpace (ULift.{u} ℤ)

/-- A grade vector with its natural-number coefficients cast to integers. -/
def integerVec {X : FinPt} (a : MonoidGamma.Vec ℕ X) :
    MonoidGamma.Vec (ULift.{u} ℤ) X :=
  coefficientVec integerCast X (StableAdams.ArithmeticFractureSquare.RigidReedyU.upV a)

/-- The integer Γ-map attached to the existing natural-number grading. -/
def integerGrade (G : GradedGamma.{u}) : G.E ⟶ integerGamma :=
  StableAdams.ArithmeticFractureSquare.RigidReedyU.gradeHom G ≫ coefficientGamma integerCast

/-- The actual integer Γ-map evaluates to the cast of the original grade. -/
theorem integerGrade_apply (G : GradedGamma.{u}) (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    (((integerGrade G).hom.app (FinPt.of n)).app K).toFun x =
      integerVec (G.grade n K x) := rfl

/-- Every graded map preserves the actual integer Γ-map. -/
theorem integerGrade_natural {G G' : GradedGamma.{u}} (φ : GradedHom G G') :
    φ.f ≫ integerGrade G' = integerGrade G := by
  unfold integerGrade
  rw [← Category.assoc, StableAdams.ArithmeticFractureSquare.RigidReedyU.gradeHom_natural]

/-- A fibre element has its specified integer grade under the actual Γ-map. -/
theorem integerGrade_fibre (G : GradedGamma.{u}) (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n)
    (K : SimplexCategoryᵒᵖ) (x : (G.fiber n I).obj K) :
    (((integerGrade G).hom.app (FinPt.of n)).app K).toFun x.1 = integerVec I :=
  congrArg integerVec x.2

/-- The actual map of Segal spectra induced by the integer grading. -/
def integerGradeSpectrum (G : GradedGamma.{u}) : G.E.nabla ⟶ integerGamma.nabla :=
  GammaSpace.nablaMap (integerGrade G)

/-- Graded maps preserve the integer grading on the actual Segal spectra. -/
theorem integerGradeSpectrum_natural {G G' : GradedGamma.{u}} (φ : GradedHom G G') :
    GammaSpace.nablaMap φ.f ≫ integerGradeSpectrum G' = integerGradeSpectrum G := by
  change nablaFunctor.map φ.f ≫ nablaFunctor.map (integerGrade G') =
    nablaFunctor.map (integerGrade G)
  rw [← Functor.map_comp, integerGrade_natural]

/-- The degree-zero integer coefficient vertex associated to a grade vector. -/
def integerVertex (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1) :
    (integerGamma.{u}.nabla.E 0).obj (op ⦋0⦌) :=
  ((integerGamma.{u}.nablaZeroIso.inv).app (op ⦋0⦌)).toFun (integerVec I)

/-- The actual level-zero spectrum map sends a grading-fibre vertex to its integer vertex. -/
theorem integerGradeSpectrum_fibre_vertex (G : GradedGamma.{u})
    (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1) (x : (G.fiber 1 I).obj (op ⦋0⦌)) :
    ((integerGradeSpectrum G).f 0).app (op ⦋0⦌)
        (((G.E.nablaZeroIso.inv).app (op ⦋0⦌)).toFun x.1) = integerVertex I := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun t => t.app (op ⦋0⦌))
      (ParametrizedSpectrification.nablaZeroIso_inv_naturality (integerGrade G))) x.1
  change ((integerGradeSpectrum G).f 0).app (op ⦋0⦌)
      (((G.E.nablaZeroIso.inv).app (op ⦋0⦌)).toFun x.1) =
    ((integerGamma.nablaZeroIso.inv).app (op ⦋0⦌)).toFun
      ((((integerGrade G).hom.app (FinPt.of 1)).app (op ⦋0⦌)).toFun x.1) at h
  exact h.trans (congrArg
    ((integerGamma.nablaZeroIso.inv).app (op ⦋0⦌)).toFun
    (integerGrade_fibre G 1 I (op ⦋0⦌) x))

/-- The actual ordered stable vertex class has the specified integer coefficient image. -/
theorem integerGradeSpectrum_stable_vertex (G : GradedGamma.{u})
    (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1) (x : (G.fiber 1 I).obj (op ⦋0⦌)) :
    stableHomotopyGroupMap (integerGradeSpectrum G) 0
        (vertexStable G.E.nabla
          (((G.E.nablaZeroIso.inv).app (op ⦋0⦌)).toFun x.1)) =
      vertexStable integerGamma.nabla (integerVertex I) := by
  exact (vertexStable_natural (integerGradeSpectrum G) _).trans
    (congrArg (vertexStable integerGamma.nabla)
      (integerGradeSpectrum_fibre_vertex G I x))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegralGrading
