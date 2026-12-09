module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.MayerVietoris
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationHomologyEquiv
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.SingularComplex
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.LocalHomotopy
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `ℤ_(p)`-homology equivalences of simply connected `p`-local objects are weak equivalences

* `isWeakHomotopyEquivalence_of_pLocal`: a based map of simply connected spaces of pointed CW
  type, with `SP p`-local higher homotopy groups at the base points, inducing isomorphisms on
  homology with coefficients `ULift ℤ_(p)` (`ℤ_(p) = (SP p)⁻¹ℤ`), is a weak homotopy equivalence
  (`SimplyConnectedRComparison` and cancellation of `ℤ_(p) ⊗ -` on local groups);
* **`isWeakEquivalence_of_pLocal_homology`**: a map `f : K ⟶ L` of simplicial sets with simply
  connected realizations and `SP p`-local positive-degree integral homology on both sides, inducing
  isomorphisms on simplicial homology with coefficients `ULift ℤ_(p)`, is a weak equivalence. The
  homotopy locality is derived (converse Serre-class theorem), not assumed.
-/

open CategoryTheory Limits AlgebraicTopology Simplicial
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

variable (p : ℕ) [Fact p.Prime]

/-- The coefficient ring `ULift ℤ_(p)`. -/
abbrev RP : Type u := ULift.{u} (LocalizationCalculus.R (ArithmeticFracture.SP p))

/-- **`ℤ_(p)`-Whitehead for `p`-local simply connected spaces.** -/
theorem isWeakHomotopyEquivalence_of_pLocal {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y))
    (x₀ : X) (y₀ : Y) (hf : f x₀ = y₀) (hX : HasPointedCWType X x₀) (hY : HasPointedCWType Y y₀)
    (hXl : ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) X x₀)))
    (hYl : ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) Y y₀)))
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} (RP.{u} p)) n).obj
      (ModuleCat.of (RP.{u} p) (RP.{u} p))).map (TopCat.ofHom f))) :
    f.IsWeakHomotopyEquivalence := by
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective x₀).2 fun n => ?_
  refine bijective_map_of_eq f hf ?_
  rcases n with _ | _ | k
  · have : Subsingleton (HomotopyGroup (Fin 0) X x₀) :=
      subsingleton_homotopyGroup_zero_of_pathConnected _
    have : Subsingleton (HomotopyGroup (Fin 0) Y y₀) :=
      subsingleton_homotopyGroup_zero_of_pathConnected _
    exact bijective_of_subsingleton _
  · have : Subsingleton (HomotopyGroup (Fin 1) X x₀) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    have : Subsingleton (HomotopyGroup (Fin 1) Y y₀) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    exact bijective_of_subsingleton _
  · have h := SimplyConnectedRComparison.bijective_lTensor_homotopyGroup
      (ArithmeticFracture.SP p) f x₀ y₀ hf hX hY hH k
    have hb := bijective_of_lTensor_bijective (S := ArithmeticFracture.SP p)
      (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) f hf)).toIntLinearMap (hXl k) (hYl k) h
    exact (Additive.toMul.bijective.comp hb).comp Additive.ofMul.bijective

/-- From local simplicial homology to local singular homology of the realization. -/
theorem isLocal_singH_real (K : SSet.{u})
    (hK : ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (HZ K (k + 1))) (k : ℕ) :
    LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
      (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) (k + 1)) := by
  have hq := StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence
    (sSetTopAdj.unit.app K) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K) (ULift.{u} ℤ)
  have hiso : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) Zl.{u} (k + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  have h1 : LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
      (mathlibH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) (k + 1)) :=
    isLocal_of_linearEquiv (asIso (SSet.homologyMap (sSetTopAdj.unit.app K) Zl.{u} (k + 1))).toLinearEquiv
      (hK k)
  exact isLocal_of_linearEquiv (abutmentEquiv (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) (k + 1)).symm h1

/-- **The weak-equivalence criterion for simplicial sets.** -/
theorem isWeakEquivalence_of_pLocal_homology {K L : SSet.{u}} (f : K ⟶ L)
    [SimplyConnectedSpace (SSet.toTop.obj K)] [SimplyConnectedSpace (SSet.toTop.obj L)]
    (hK : ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (HZ K (k + 1)))
    (hL : ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (HZ L (k + 1)))
    (hH : ∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of (RP.{u} p) (RP.{u} p)) n)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (SSet.toTop.obj K))
  let g : C(SSet.toTop.obj K, SSet.toTop.obj L) := (SSet.toTop.map f).hom
  have hXl := fun k => isLocal_pi_of_isLocal_singH p (ModP.hasPointedCWType_real K x₀)
    (isLocal_singH_real p K hK) k
  have hYl := fun k => isLocal_pi_of_isLocal_singH p (ModP.hasPointedCWType_real L (g x₀))
    (isLocal_singH_real p L hL) k
  -- the homology hypothesis on the realizations, through the unit
  have hH' : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} (RP.{u} p)) n).obj
      (ModuleCat.of (RP.{u} p) (RP.{u} p))).map (TopCat.ofHom g)) := by
    intro n
    have hqK := StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence
      (sSetTopAdj.unit.app K) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K) (RP.{u} p)
    have hqL := StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence
      (sSetTopAdj.unit.app L) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit L) (RP.{u} p)
    have iK : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
    have iL : IsIso (SSet.homologyMap (sSetTopAdj.unit.app L) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
    have hnat : sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) =
        f ≫ sSetTopAdj.unit.app L := (sSetTopAdj.unit.naturality f).symm
    have hc : SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n ≫
        SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n =
        SSet.homologyMap f (ModuleCat.of (RP.{u} p) (RP.{u} p)) n ≫
          SSet.homologyMap (sSetTopAdj.unit.app L) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n := by
      rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, hnat]
    have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n ≫
        SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n) := by
      rw [hc]; infer_instance
    have := IsIso.of_isIso_comp_left
      (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n)
      (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of (RP.{u} p) (RP.{u} p)) n)
    exact this
  exact StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakHomotopyEquivalence_of_continuousMap
    (isWeakHomotopyEquivalence_of_pLocal p g x₀ (g x₀) rfl (ModP.hasPointedCWType_real K x₀)
      (ModP.hasPointedCWType_real L (g x₀)) hXl hYl hH')

end StableAdams.ArithmeticFractureSquare.SerreLocal
