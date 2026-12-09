module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
public import StableAdams.Topology.Homotopy.Telescope.Basic
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationHomologyEquiv
import StableAdams.AlgebraicTopology.Completion.Rational.Whitehead
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Whitehead theorem for simply connected spaces and simplicial sets

`SimplyConnectedRComparison.bijective_lTensor_homotopyGroup` holds for every submonoid `S ⊆ ℤ`. Taking
`S = ⊥` (so `S⁻¹ℤ = ℤ` and every abelian group is `S`-local) gives:

* `isLocal_bot`: every abelian group is `⊥`-local;
* **`isWeakHomotopyEquivalence_of_integral`**: a based map of simply connected spaces of pointed CW type inducing
  isomorphisms on singular homology with coefficients `ULift (⊥⁻¹ℤ)` is a weak homotopy equivalence;
* **`isWeakEquivalence_of_integralHomology`**: a map `f : K ⟶ L` of simplicial sets (with a point of `|K|`) whose
  realizations are simply connected and which induces isomorphisms on simplicial homology with coefficients
  `ULift (⊥⁻¹ℤ)` is a weak equivalence (no Kan condition: the realizations have pointed CW type).
-/

open CategoryTheory Simplicial TensorProduct AlgebraicTopology
open scoped Topology.Homotopy Topology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

/-- The integral coefficient ring `⊥⁻¹ℤ`. -/
abbrev RZ : Type := ULift.{0} (LocalizationCalculus.R (⊥ : Submonoid ℤ))

theorem isLocal_bot (A : Type*) [AddCommGroup A] : LocalizationCalculus.IsLocal (⊥ : Submonoid ℤ) A := by
  intro s hs
  rw [Submonoid.mem_bot] at hs
  subst hs
  simp only [one_smul]
  exact Function.bijective_id

/-- **The integral Whitehead theorem (spaces).** -/
theorem isWeakHomotopyEquivalence_of_integral {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y))
    (x₀ : X) (y₀ : Y) (hf : f x₀ = y₀) (hX : Telescope.HasPointedCWType X x₀)
    (hY : Telescope.HasPointedCWType Y y₀)
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} RZ) n).obj
        (ModuleCat.of RZ RZ)).map (TopCat.ofHom f))) :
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
  · have h := SimplyConnectedRComparison.bijective_lTensor_homotopyGroup (⊥ : Submonoid ℤ) f x₀ y₀ hf hX hY hH k
    have hb := bijective_of_lTensor_bijective (S := (⊥ : Submonoid ℤ))
      (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) f hf)).toIntLinearMap (isLocal_bot _) (isLocal_bot _) h
    exact (Additive.toMul.bijective.comp hb).comp Additive.ofMul.bijective

section SSet

open StableAdams.GammaSpaceHomotopyTheory

variable {K L : SSet.{0}}

/-- The realization of an integral homology equivalence is an integral singular homology isomorphism. -/
theorem isIso_singularHomology_realization_integral {f : K ⟶ L}
    (hf : ∀ n, IsIso (SSet.homologyMap f (ModuleCat.of RZ RZ) n)) (n : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of RZ RZ) n) := by
  have hu := sSetTopAdj.unit.naturality f
  have hK : ∀ k, IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of RZ RZ) k) := fun k =>
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((quasiIso_chainComplexMap_of_weakEquivalence _ (KanQuillen.isWeakEquivalence_unit K)
        (ModuleCat.of RZ RZ)).quasiIsoAt k)
  have hL : ∀ k, IsIso (SSet.homologyMap (sSetTopAdj.unit.app L) (ModuleCat.of RZ RZ) k) := fun k =>
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((quasiIso_chainComplexMap_of_weakEquivalence _ (KanQuillen.isWeakEquivalence_unit L)
        (ModuleCat.of RZ RZ)).quasiIsoAt k)
  have e : sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) = f ≫ sSetTopAdj.unit.app L := hu.symm
  have h2 : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f))
      (ModuleCat.of RZ RZ) n) := by
    rw [e, SSet.homologyMap_comp]
    have := hf n
    have := hL n
    infer_instance
  rw [SSet.homologyMap_comp] at h2
  have := hK n
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of RZ RZ) n)
    (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of RZ RZ) n)

/-- **The integral Whitehead theorem (simplicial sets).** A map of simplicial sets with simply connected realizations
inducing isomorphisms on integral simplicial homology is a weak equivalence. -/
theorem isWeakEquivalence_of_integralHomology (f : K ⟶ L) (p : SSet.toTop.obj K)
    [SimplyConnectedSpace (SSet.toTop.obj K)] [SimplyConnectedSpace (SSet.toTop.obj L)]
    (hf : ∀ n, IsIso (SSet.homologyMap f (ModuleCat.of RZ RZ) n)) : SSetW.IsWeakEquivalence f := by
  have hw := isWeakHomotopyEquivalence_of_integral (SSet.toTop.map f).hom p
    ((SSet.toTop.map f).hom p) rfl
    (CWCat.hasPointedCWType_of_cw inferInstance _) (CWCat.hasPointedCWType_of_cw inferInstance _)
    (fun n => isIso_singularHomology_realization_integral hf n)
  exact isWeakHomotopyEquivalence_of_continuousMap hw

end SSet

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
