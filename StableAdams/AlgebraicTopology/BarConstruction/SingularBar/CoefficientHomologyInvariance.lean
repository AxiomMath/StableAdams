module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
public import Mathlib.Topology.Algebra.Group.Units
public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.BorelGeneralLinear
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.CoefficientHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Group change in action bars with arbitrary coefficients; `B_sing GL_n`

* `quasiIso_singNerveMap_of_level_homotopyEquiv'_coeff`, `quasiIso_actMap_of_group_homotopyEquiv_coeff`:
  a continuous homomorphism `φ : H →* G` which is the forward map of a homotopy equivalence induces an
  `A`-homology isomorphism of action bars (the inverse need not be a homomorphism);
* `isIso_homologyMap_BUGL`: the inclusion `U(n) ⊂ GL_n` (the whole polar deformation) induces
  integral homology isomorphisms `B_sing U(n) ⟶ B_sing GL_n`;
* **`fgm_BGL`**: every `H_p(B_sing GL_n(ℂ); ℤ)` is finitely generated.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {R : Type} [Ring R] (A : ModuleCat.{0} R)

/-- Level homotopy equivalences with the level maps as forward maps, coefficients `A`. -/
theorem quasiIso_singNerveMap_of_level_homotopyEquiv'_coeff {B C : ContArrowCat.{0}}
    (Φ : ContArrowFunctor B C)
    (e : ∀ p : ℕ, ContinuousMap.HomotopyEquiv (B.internalNerve.obj (op ⦋p⦌)) (C.internalNerve.obj (op ⦋p⦌)))
    (he : ∀ p, ⇑(e p).toFun = ⇑(Φ.nerveMap.app (op ⦋p⦌))) :
    QuasiIso (SSet.chainComplexMap Φ.singNerveMap A) := by
  refine quasiIso_singNerveMap_of_level_homotopyEquiv_coeff A Φ (fun p => TopCat.ofHom (e p).invFun)
    (fun p => ?_) (fun p => ?_)
  · refine (e p).left_inv.some.cast ?_ rfl
    ext x
    change (e p).invFun ((e p).toFun x) = (e p).invFun ((Φ.nerveMap.app (op ⦋p⦌)) x)
    rw [he p]
  · refine (e p).right_inv.some.cast ?_ rfl
    ext x
    change (e p).toFun ((e p).invFun x) = (Φ.nerveMap.app (op ⦋p⦌)) ((e p).invFun x)
    rw [he p]

section GroupChange

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {X : Type} [TopologicalSpace X] (α : ContRightAction X H) (β : ContRightAction X G)

/-- **Homotopy invariance of action bars in the group, coefficients `A`.** -/
theorem quasiIso_actMap_of_group_homotopyEquiv_coeff (φ : H →* G) (hφ : Continuous φ)
    (hfφ : ∀ x g, id (α.act x g) = β.act (id x) (φ g)) (e : ContinuousMap.HomotopyEquiv H G)
    (he : ∀ h, e h = φ h)
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → H))]
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → G))] :
    QuasiIso (SSet.chainComplexMap (actMap α β id continuous_id φ hφ hfφ) A) :=
  quasiIso_singNerveMap_of_level_homotopyEquiv'_coeff A _ (fun p => actGroupLevelHomotopyEquiv α β e p)
    (fun p => actGroupLevelHomotopyEquiv_apply α β φ hφ hfφ e he p)

end GroupChange

/-- The bar map `B_sing U(n) ⟶ B_sing GL_n` of the inclusion. -/
abbrev buGLMap (n : ℕ) : singBar (U n) ⟶ singBar (MatrixUnits n) :=
  actMap (pointAction (U n)) (pointAction (MatrixUnits n)) id continuous_id (uLift (Fin n)).ρ
    continuous_uLift (fun _ _ => rfl)

theorem isIso_homologyMap_BUGL (n p : ℕ) : IsIso (SSet.homologyMap (buGLMap n) intCoeff p) := by
  obtain ⟨e, he⟩ := unitary_inclusion_homotopyEquiv n
  have hq := quasiIso_actMap_of_group_homotopyEquiv_coeff intCoeff (pointAction (U n))
    (pointAction (MatrixUnits n)) (uLift (Fin n)).ρ continuous_uLift (fun _ _ => rfl) e he
  exact (quasiIsoAt_iff_isIso_homologyMap _ p).mp ((quasiIso_iff _).1 hq p)

/-- **`H_p(B_sing GL_n(ℂ); ℤ)` is finitely generated.** -/
theorem fgm_BGL (n p : ℕ) : FGM ((singBar (MatrixUnits n)).homology intCoeff p) := by
  have := isIso_homologyMap_BUGL n p
  exact fgm_of_iso (asIso (SSet.homologyMap (buGLMap n) intCoeff p)) (fgm_BU n (Fin n) (Fintype.card_fin n) p)

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
