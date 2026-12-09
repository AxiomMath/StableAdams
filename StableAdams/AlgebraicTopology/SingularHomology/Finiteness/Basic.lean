module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology
open StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

universe u

namespace StableAdams.AnalyticFiniteHomology

abbrev pointHomology (k : Type u) [Field k] (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} k :=
  SSet.homology (TopCat.toSSet.obj X) (ModuleCat.of k k) n

def HasFiniteHomology (k : Type u) [Field k] (X : TopCat.{u}) : Prop :=
  ∀ n, FiniteDimensional k (pointHomology k X n)

variable (k : Type u) [Field k]

lemma finiteHomology_of_isEmpty (X : TopCat.{u}) [IsEmpty X] : HasFiniteHomology k X := by
  intro n
  have : (TopCat.toSSet.obj X).HasDimensionLT 0 :=
    (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun h ↦ by
      obtain ⟨σ⟩ := h
      exact isEmptyElim (TopCat.toSSetObj₀Equiv σ)
  have hz := SSet.isZero_homology_of_hasDimensionLT (TopCat.toSSet.obj X)
    (ModuleCat.of k k) n 0 (Nat.zero_le n)
  have : Subsingleton (pointHomology k X n) := ModuleCat.subsingleton_of_isZero hz
  infer_instance

lemma finiteHomology_of_contractible (X : TopCat.{u}) [ContractibleSpace X] :
    HasFiniteHomology k X := by
  intro n
  exact ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of k k) X n

lemma finiteHomology_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (h : HasFiniteHomology k (TopCat.of Y)) : HasFiniteHomology k (TopCat.of X) := by
  intro n
  have : Module.Finite k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).obj (TopCat.of Y)) := h n
  exact Module.Finite.equiv (e.singularHomologyIso (ModuleCat.of k k) n).symm.toLinearEquiv

lemma finiteHomology_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : HasFiniteHomology k (TopCat.of Y)) :
    HasFiniteHomology k (TopCat.of X) :=
  finiteHomology_of_homotopyEquiv k e.toHomotopyEquiv h

variable [Finite k]

lemma finiteHomology_of_two_open {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hHU : HasFiniteHomology k (TopCat.of U))
    (hHV : HasFiniteHomology k (TopCat.of V))
    (hHI : HasFiniteHomology k (TopCat.of ↥(U ∩ V))) : HasFiniteHomology k X := by
  have hb (n : ℕ) : AddGroup.FG ((pointHomology k (TopCat.of U) n ⊞
      pointHomology k (TopCat.of V) n) : ModuleCat.{u} k) := by
    have := hHU n
    have := hHV n
    have : Finite (pointHomology k (TopCat.of U) n) := Module.finite_of_finite k
    have : Finite (pointHomology k (TopCat.of V) n) := Module.finite_of_finite k
    exact fgm_of_iso (ModuleCat.biprodIsoProd _ _).symm inferInstance
  intro n
  have hfg : AddGroup.FG (pointHomology k X n) := by
    cases n with
    | zero =>
      let f := SSet.mayerVietorisFromBiprod (ModuleCat.of k k)
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 0
      have : Epi f := TopCat.epi_mayerVietorisFromBiprod_zero (ModuleCat.of k k) hUV
      exact fgm_of_epi f (hb 0)
    | succ n =>
      have := hHI n
      have : Finite (pointHomology k (TopCat.of ↥(U ∩ V)) n) := Module.finite_of_finite k
      exact fg_X₂_of_exact _
        (TopCat.mayerVietoris_exact₃ (ModuleCat.of k k) hU hV hUV (n + 1) n)
        (hb (n + 1)) inferInstance
  have : Module.Finite ℤ (pointHomology k X n) := Module.Finite.iff_addGroup_fg.mpr hfg
  exact Module.Finite.of_restrictScalars_finite ℤ k _

end StableAdams.AnalyticFiniteHomology
