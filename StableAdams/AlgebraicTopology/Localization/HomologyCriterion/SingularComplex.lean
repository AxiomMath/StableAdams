module

public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.MayerVietoris
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.LocalHomology
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.LocalHomotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local positive-degree homology of singular complexes

* `isLocal_pi_of_joined`: in a path-connected space, `SP p`-locality of `π_{k+2}` at one point
  gives it at every point (basepoint change);
* **`posLocal_sing`**: for a simply connected space `Z` whose `π_{k+2}` are `SP p`-local, `Sing Z` is
  connected and its positive-degree integral homology is `SP p`-local. The CW-type hypothesis of the
  Serre-class theorem is met by the realization `|Sing Z|` (a CW complex), which is
  simply connected with local higher homotopy through the counit `|Sing Z| → Z` (a weak homotopy
  equivalence); homology is transported along the unit `Sing Z → Sing |Sing Z|` (a weak equivalence,
  hence a quasi-isomorphism of chains).
-/

open CategoryTheory Limits AlgebraicTopology Simplicial
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.SerreSS
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

variable (p : ℕ) [Fact p.Prime]

/-- Locality transfers along a linear equivalence over any ring. -/
theorem isLocal_of_linearEquiv {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {_ : Module R M} {_ : Module R N} {S : Submonoid ℤ} (e : M ≃ₗ[R] N) (h : LocalizationCalculus.IsLocal S M) :
    LocalizationCalculus.IsLocal S N :=
  isLocal_of_addEquiv e.toAddEquiv h

/-- Locality of `π_{k+2}` is independent of the basepoint along a path. -/
theorem isLocal_pi_of_joined {X : Type*} [TopologicalSpace X] {x y : X} (δ : Path x y) (k : ℕ)
    (h : LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) X x))) :
    LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) X y)) :=
  isLocal_of_addEquiv (MulEquiv.toAdditive (StableAdams.ArithmeticFractureSquare.Serre.basepointChangeMulEquiv δ (k + 2))) h

/-- **Singular complexes of simply connected spaces with local homotopy.** -/
theorem posLocal_sing (Z : TopCat.{u}) [SimplyConnectedSpace Z] (z₀ : Z)
    (hloc : ∀ k : ℕ, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) Z z₀))) :
    (TopCat.toSSet.obj Z).IsConnected ∧
      ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (HZ (TopCat.toSSet.obj Z) (k + 1)) := by
  refine ⟨inferInstance, fun k => ?_⟩
  let Y := TopCat.toSSet.obj Z
  let W := SSet.toTop.obj Y
  let ε : C(W, Z) := (sSetTopAdj.counit.app Z).hom
  have : PathConnectedSpace ((𝟭 TopCat.{u}).obj Z) := inferInstanceAs (PathConnectedSpace Z)
  have : SimplyConnectedSpace ((𝟭 TopCat.{u}).obj Z) := inferInstanceAs (SimplyConnectedSpace Z)
  obtain ⟨hs0, hi0, hπ⟩ := StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit Z
  obtain ⟨w, -⟩ := hs0 z₀
  have : PathConnectedSpace W :=
    { nonempty := ⟨w⟩
      joined := fun e e' => hi0 e e' (PathConnectedSpace.joined _ _) }
  have hsub : Subsingleton (HomotopyGroup (Fin 1) W w) := by
    have : Subsingleton (HomotopyGroup (Fin 1) ((𝟭 TopCat.{u}).obj Z) ((sSetTopAdj.counit.app Z).hom w)) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    exact (hπ 1 w).1.subsingleton
  have : SimplyConnectedSpace W := simplyConnectedSpace_of_subsingleton_pi1_at w hsub
  -- higher homotopy of `W` at `w`
  have hlocW : ∀ j : ℕ, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
      (Additive (π_ (j + 2) W w)) := fun j => by
    have hZ := isLocal_pi_of_joined p (PathConnectedSpace.somePath z₀ (ε w)) j (hloc j)
    let e : π_ (j + 2) W w ≃* π_ (j + 2) Z (ε w) :=
      MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (j + 2)) ε rfl) (hπ (j + 2) w)
    exact isLocal_of_addEquiv (MulEquiv.toAdditive e).symm hZ
  -- the Serre-class theorem on the CW complex `W`
  have hW := isLocal_singH_succ p (ModP.hasPointedCWType_real Y w) hlocW k
  have hWm : LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
      (mathlibH (ULift.{u} ℤ) (TopCat.of W) (k + 1)) :=
    isLocal_of_linearEquiv (abutmentEquiv (ULift.{u} ℤ) (TopCat.of W) (k + 1)) hW
  -- the unit `Y → Sing |Y|` is a quasi-isomorphism
  have hq := StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence
    (sSetTopAdj.unit.app Y) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit Y) (ULift.{u} ℤ)
  have hiso : IsIso (SSet.homologyMap (sSetTopAdj.unit.app Y) Zl.{u} (k + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  exact isLocal_of_linearEquiv
    (asIso (SSet.homologyMap (sSetTopAdj.unit.app Y) Zl.{u} (k + 1))).symm.toLinearEquiv hWm

open StableAdams.GammaSpaceHomotopyTheory
 StableAdams.SectionedFibrationClassification

end StableAdams.ArithmeticFractureSquare.SerreLocal
