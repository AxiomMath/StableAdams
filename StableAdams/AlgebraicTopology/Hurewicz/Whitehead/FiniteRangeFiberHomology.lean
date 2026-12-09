module

public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.Isomorphism
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.MappingPathHomology
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.AcyclicFiber
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite-range homology of the actual mapping-path fibration

A homology isomorphism through degree N and an epimorphism in degree N+1
kill the positive homology of the mapping-path fibre through degree N.
This is the homology Whitehead argument with its finite hypotheses
made explicit and with integral coefficients in the universe of the spaces.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.AbelianPresentation TauCeti
open StableAdams.ConnectiveComplexKTheory.HZ.Whitehead HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

private def constHomotopyEquivU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ContinuousMap.HomotopyEquiv X (mappingPath f) where
  toFun := mappingPathConst f
  invFun := mappingPathPr f
  left_inv := by rw [mappingPathPr_comp_const]
  right_inv := ⟨mappingPathConstPrHomotopy f⟩

/-- The actual constant section induces an integral homology isomorphism in every degree. -/
theorem mappingPathConst_homology_isIsoU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)))
      (ModuleCat.of KZ.{u} KZ.{u}) n) := by
  have hc : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)).hom :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (constHomotopyEquivU f)
  exact StableAdams.ConnectiveComplexKTheory.Connectivity.isIso_homologyMap_of_kanW _ _ ((StableAdams.GammaSpaceHomotopyTheory.kanW_sing_iff _).2 hc) n

private abbrev finiteEndP {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : TopCat.of (mappingPath f) ⟶ TopCat.of Y :=
  TopCat.ofHom (endpointMap f)

private instance {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Fibration (TopCat.toSSet.map (finiteEndP f)) :=
  isKanFibration_toSSet_map (finiteEndP f) (isSerreFibration_endpointMap f)

/-- A degreewise homology isomorphism passes to the actual endpoint fibration. -/
theorem mappingPathEndpoint_homology_isIsoU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (h : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) n)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (endpointMap f)))
      (ModuleCat.of KZ.{u} KZ.{u}) n) := by
  have hc := mappingPathConst_homology_isIsoU f n
  have hcomp : (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)) ≫
      finiteEndP f = TopCat.ofHom f := by ext z; rfl
  rw [← hcomp, Functor.map_comp, SSet.homologyMap_comp] at h
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (TopCat.toSSet.map
    (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)))
    (ModuleCat.of KZ.{u} KZ.{u}) n) _

/-- A degreewise homology epimorphism passes to the actual endpoint fibration. -/
theorem mappingPathEndpoint_homology_epiU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (h : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) n)) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (endpointMap f)))
      (ModuleCat.of KZ.{u} KZ.{u}) n) := by
  have hcomp : (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)) ≫
      finiteEndP f = TopCat.ofHom f := by ext z; rfl
  rw [← hcomp, Functor.map_comp, SSet.homologyMap_comp] at h
  exact epi_of_epi (SSet.homologyMap (TopCat.toSSet.map
    (TopCat.ofHom (mappingPathConst f) : TopCat.of X ⟶ TopCat.of (mappingPath f)))
    (ModuleCat.of KZ.{u} KZ.{u}) n) _

private theorem endpoint_serreProj_formula {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ⇑((serreProj KZ.{u} (finiteEndP f)).Hmap n) =
      (abutmentEquiv KZ.{u} (TopCat.of Y) n).symm ∘
        (SSet.homologyMap (TopCat.toSSet.map (finiteEndP f)) (ModuleCat.of KZ.{u} KZ.{u}) n).hom ∘
          (abutmentEquiv KZ.{u} (TopCat.of (mappingPath f)) n) := by
  funext h
  simp only [Function.comp_apply]
  rw [← abutmentEquiv_serreProj, LinearEquiv.symm_apply_apply]

private theorem simplyConnected_ofU {Z : Type u}
    [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z)
    (h : Subsingleton (HomotopyGroup (Fin 1) Z z)) : SimplyConnectedSpace Z := by
  have hA : Subsingleton (FundamentalGroup Z z) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z)).symm.subsingleton
  have hE : Subsingleton (FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z) :=
    (CategoryTheory.End.homEquiv (X := FundamentalGroupoid.mk z)).symm.subsingleton
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  let d : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have h1 : d ≫ (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶
      FundamentalGroupoid.mk x) ≫ inv d = 𝟙 (FundamentalGroupoid.mk z) := hE.elim _ _
  have h2 : @Eq (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x)
      (Path.Homotopic.Quotient.mk γ) (𝟙 (FundamentalGroupoid.mk x)) := by
    rw [← cancel_epi d, ← cancel_mono (inv d)]
    simpa using h1
  exact Quotient.exact h2

/-- Finite homology comparison kills fibre homology throughout the same positive range. -/
theorem mappingPathFiber_homology_subsingletonU {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y))
    (hX1 : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y)) (N : ℕ)
    (hIso : ∀ i, i ≤ N → IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) i))
    (hEpi : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of KZ.{u} KZ.{u}) (N + 1)))
    (y₀ : Y) (m : ℕ) (hm : 0 < m) (hmN : m ≤ N) :
    Subsingleton (singH KZ.{u} (fiberTop (finiteEndP f) y₀) m) := by
  have : SimplyConnectedSpace Y := simplyConnected_ofU y₀ (hY1 y₀)
  have : PathConnectedSpace (fiberTop (finiteEndP f) y₀) :=
    (mappingPathFiber_simple f hX1 hY1 y₀).1
  let _ : Fact (AddGroup.FG KZ.{u}) :=
    ⟨StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_of_addEquiv kzEquiv.symm.toAddEquiv
      ((StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_iff_moduleFinite).2 inferInstance)⟩
  have hi : ∀ i, i ≤ N → Function.Injective ((serreProj KZ.{u} (finiteEndP f)).Hmap i) := by
    intro i hi
    have hb := (ConcreteCategory.isIso_iff_bijective _).1
      (mappingPathEndpoint_homology_isIsoU f i (hIso i hi))
    rw [endpoint_serreProj_formula]
    exact ((abutmentEquiv KZ.{u} _ i).symm.bijective.comp
      (hb.comp (abutmentEquiv KZ.{u} _ i).bijective)).1
  have he : ∀ i, i ≤ N + 1 → Function.Surjective
      ((serreProj KZ.{u} (finiteEndP f)).Hmap i) := by
    intro i hi
    have h : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of KZ.{u} KZ.{u}) i) := by
      by_cases hle : i ≤ N
      · have := hIso i hle
        infer_instance
      · have heq : i = N + 1 := by omega
        subst i
        exact hEpi
    have hs := (ModuleCat.epi_iff_surjective _).1 (mappingPathEndpoint_homology_epiU f i h)
    rw [endpoint_serreProj_formula]
    exact (abutmentEquiv KZ.{u} _ i).symm.surjective.comp
      (hs.comp (abutmentEquiv KZ.{u} _ i).surjective)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    exact fibre_homology_subsingleton KZ.{u} (finiteEndP f) y₀ m hm
      (fun i hi hi' => ih i hi' hi (by omega)) (hi m hmN) (he (m + 1) (by omega))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
