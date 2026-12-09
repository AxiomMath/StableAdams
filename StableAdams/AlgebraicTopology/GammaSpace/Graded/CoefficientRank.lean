module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.CoefficientComponents
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.IntegralGrading
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Additive rank on the actual ordered coefficient spectrum

Coefficient naturality and the two projections from product coefficients prove
additivity of the ordered stable vertex classes. Their bijectivity identifies
stable π₀ with the original group of coefficients, at the same universe.

The product-projection argument follows that of `HZ.vertexClass_add`, but all classes
here use `StableAdams.SuspensionSpectrumHomEquiv.vertexStable` directly.
-/

open CategoryTheory Limits Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.LevelToStableHomotopyGroup
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalCoefficientRank
open SegalIntegralGrading SegalCoefficientComponents

variable {M M' : Type u} [AddCommGroup M] [AddCommGroup M']

/-- Coefficient maps send the literal zero-space coefficient vertex to its image vertex. -/
theorem coefficientVertex_natural (φ : M →+ M') (m : M) :
    ((GammaSpace.nablaMap (coefficientGamma φ)).f 0).app (op ⦋0⦌)
      (coefficientVertex M m) = coefficientVertex M' (φ m) := by
  have h := congrArg
    (fun t : (gammaSpace M).obj.obj (FinPt.of 1) ⟶ (gammaSpace M').nabla.E 0 =>
      (t.app (op ⦋0⦌)).toFun (single m))
    (ParametrizedSpectrification.nablaZeroIso_inv_naturality (coefficientGamma φ))
  have hs : coefficientVec φ (FinPt.of 1) (single m) = single (φ m) := by
    apply vec_one_ext
    simp only [coefficientVec, single_one]
  exact h.trans (congrArg (((gammaSpace M').nablaZeroIso.inv).app (op ⦋0⦌)).toFun hs)

/-- Naturality of the actual ordered stable coefficient class. -/
theorem coefficientClass_natural (φ : M →+ M') (m : M) :
    stableHomotopyGroupMap (GammaSpace.nablaMap (coefficientGamma φ)) 0 (coefficientClass M m) =
      coefficientClass M' (φ m) :=
  (vertexStable_natural _ _).trans
    (congrArg (vertexStable (gammaSpace M').nabla) (coefficientVertex_natural φ m))

/-- The coefficient-zero vertex is the literal pointed zero-space vertex. -/
theorem coefficientVertex_zero (M : Type u) [AddCommGroup M] :
    coefficientVertex M 0 = (((gammaSpace M).nabla.E 0).obj (op ⦋0⦌)).point := by
  have hs : single (0 : M) = (((gammaSpace M).obj.obj (FinPt.of 1)).obj (op ⦋0⦌)).point := by
    apply Subtype.ext
    funext s
    change (single (0 : M)).1 s = 0
    simp [single]
  exact (congrArg (((gammaSpace M).nablaZeroIso.inv).app (op ⦋0⦌)).toFun hs).trans
    (((gammaSpace M).nablaZeroIso.inv).app (op ⦋0⦌)).map_point

/-- The actual realized basepoint is the realized pointed vertex, at every universe. -/
theorem realBase_eq_point_vertex (X : PtSSet.{u}) :
    PtSSet.realBase X = RealizationPiZero.vertex (X.obj (op ⦋0⦌)).point := by
  let K : SSet.{u} := Δ[0]
  let L : SSet.{u} := PtSSet.toSSet.obj X
  let x₀ : K.obj (op ⦋0⦌) :=
    SSet.stdSimplex.objEquiv (n := ⦋0⦌) (m := op ⦋0⦌) |>.symm (𝟙 ⦋0⦌)
  have h : RealizationPiZero.vertex (K := L)
      ((PtSSet.basepoint X).app (op ⦋0⦌) x₀) =
      SSet.toTop.map (PtSSet.basepoint X) (RealizationPiZero.vertex (K := K) x₀) :=
    RealizationPiZero.vertex_naturality (K := K) (L := L) (PtSSet.basepoint X) x₀
  have hc : SSet.toTop.map (PtSSet.basepoint X)
      (RealizationPiZero.vertex (K := K) x₀) = PtSSet.realBase X :=
    PtSSet.toTop_map_const_eq_realBase (X := X) (A := K) (PtSSet.basepoint X)
      (fun _ _ => rfl) (RealizationPiZero.vertex (K := K) x₀)
  exact (h.trans hc).symm

/-- A pointed level-zero vertex has zero actual ordered stable class. -/
theorem vertexStable_point (E : Spectrum.{u}) :
    vertexStable E ((E.E 0).obj (op ⦋0⦌)).point = 0 := by
  have hv : componentHomotopy E (SSet.π₀.mk ((E.E 0).obj (op ⦋0⦌)).point) =
      Quotient.mk _ (GenLoop.const : GenLoop (Fin 0) |PtSSet.toSSet.obj (E.E 0)| (E.rb 0)) := by
    apply HomotopyGroup.pi0EquivZerothHomotopy.injective
    simp only [componentHomotopy, Equiv.trans_apply, Equiv.apply_symm_apply]
    change ZerothHomotopy.mk (RealizationPiZero.vertex ((E.E 0).obj (op ⦋0⦌)).point) =
      ZerothHomotopy.mk (E.rb 0)
    exact congrArg ZerothHomotopy.mk (realBase_eq_point_vertex (E.E 0)).symm
  have h0 : E.suspMap 0 0 (Quotient.mk _ GenLoop.const) = Quotient.mk _ GenLoop.const :=
    congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => E.realStruct_base 0 _))
  have h1 : E.suspMap 1 1 (Quotient.mk _ GenLoop.const) = Quotient.mk _ GenLoop.const :=
    congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => E.realStruct_base 1 _))
  unfold vertexStable componentStable levelToOrdered twoSusp
  rw [hv]
  change tailLeg E 0 0 (Additive.ofMul (E.suspMap 1 1 (E.suspMap 0 0 _))) = 0
  rw [h0, h1, ← HomotopyGroup.one_def]
  exact map_zero (tailLeg E 0 0)

/-- Zero coefficients have zero actual ordered stable class. -/
theorem coefficientClass_zero (M : Type u) [AddCommGroup M] : coefficientClass M 0 = 0 := by
  unfold coefficientClass
  rw [coefficientVertex_zero]
  exact vertexStable_point _

/-- The two coefficient projections jointly detect all ordered stable classes of product coefficients. -/
theorem coefficient_projections_injective (M : Type u) [AddCommGroup M]
    (x y : (gammaSpace (M × M)).nabla.stableHomotopyGroup 0)
    (h₁ : stableHomotopyGroupMap (GammaSpace.nablaMap (coefficientGamma (AddMonoidHom.fst M M))) 0 x =
      stableHomotopyGroupMap (GammaSpace.nablaMap (coefficientGamma (AddMonoidHom.fst M M))) 0 y)
    (h₂ : stableHomotopyGroupMap (GammaSpace.nablaMap (coefficientGamma (AddMonoidHom.snd M M))) 0 x =
      stableHomotopyGroupMap (GammaSpace.nablaMap (coefficientGamma (AddMonoidHom.snd M M))) 0 y) : x = y := by
  obtain ⟨a, rfl⟩ := (coefficientClass_bijective (M × M)).surjective x
  obtain ⟨b, rfl⟩ := (coefficientClass_bijective (M × M)).surjective y
  rw [coefficientClass_natural, coefficientClass_natural] at h₁ h₂
  exact congrArg (coefficientClass (M × M))
    (Prod.ext ((coefficientClass_bijective M).injective h₁)
      ((coefficientClass_bijective M).injective h₂))

/-- Addition of coefficients agrees with the actual stable group addition. -/
theorem coefficientClass_add (M : Type u) [AddCommGroup M] (a b : M) :
    coefficientClass M (a + b) = coefficientClass M a + coefficientClass M b := by
  let p₁ := AddMonoidHom.fst M M
  let p₂ := AddMonoidHom.snd M M
  have h : coefficientClass (M × M) (a, b) =
      coefficientClass (M × M) (a, 0) + coefficientClass (M × M) (0, b) := by
    apply coefficient_projections_injective M
    · rw [map_add, coefficientClass_natural, coefficientClass_natural, coefficientClass_natural]
      change coefficientClass M a = coefficientClass M a + coefficientClass M 0
      rw [coefficientClass_zero, add_zero]
    · rw [map_add, coefficientClass_natural, coefficientClass_natural, coefficientClass_natural]
      change coefficientClass M b = coefficientClass M 0 + coefficientClass M b
      rw [coefficientClass_zero, zero_add]
  have h' := congrArg (stableHomotopyGroupMap (GammaSpace.nablaMap (coefficientGamma (p₁ + p₂))) 0) h
  rw [map_add, coefficientClass_natural, coefficientClass_natural, coefficientClass_natural] at h'
  simpa [p₁, p₂] using h'

/-- The original group of coefficients identifies additively with actual ordered stable π₀. -/
def coefficientAddEquiv (M : Type u) [AddCommGroup M] :
    M ≃+ (gammaSpace M).nabla.stableHomotopyGroup 0 :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (coefficientClass M) (coefficientClass_add M))
    (coefficientClass_bijective M)

/-- The additive identification uses the literal ordered stable coefficient vertex. -/
theorem coefficientAddEquiv_apply (M : Type u) [AddCommGroup M] (m : M) :
    coefficientAddEquiv M m = vertexStable (gammaSpace M).nabla (coefficientVertex M m) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalCoefficientRank
