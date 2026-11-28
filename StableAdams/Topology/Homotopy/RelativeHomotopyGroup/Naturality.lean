module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.MapHom
import Mathlib.Algebra.FiveLemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative isomorphisms from absolute ones

In the relative-cube model (the groups `π_rel`), a based pair map whose ambient and subspace maps
are bijective on all absolute homotopy groups is bijective on relative groups in degree `≥ 3`
(`mapHom_bijective_of_abs`), by the five lemma applied to the actual pair sequences
(`mapHom_bijective_of_abs_degrees`). The file also records the mapping property of kification
for compactly generated sources (`continuous_toKSpace_of`) and the subspace `A` viewed in `k X`
(`kSub`).
-/

open scoped unitInterval Topology Topology.Homotopy

universe u v w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

/-! ### Absolute isomorphisms give relative isomorphisms -/

section FiveLemma

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} {a : A} {b : B}

/-- The five-lemma chase on the actual pair sequences, in relative degree `n + 2`. -/
theorem mapHom_bijective_of_abs_degrees (n : ℕ) (f : BasedPairMap A B a b)
    (hX2 : Function.Bijective
      (HomotopyGroup.map (N := Fin (n + 2)) f.toContinuousMap f.map_basepoint'))
    (hX1 : Function.Bijective
      (HomotopyGroup.map (N := Fin (n + 1)) f.toContinuousMap f.map_basepoint'))
    (hA2 : Function.Bijective
      (HomotopyGroup.map (N := Fin (n + 2)) f.subspaceMap f.subspaceMap_basepoint))
    (hA1 : Function.Bijective
      (HomotopyGroup.map (N := Fin (n + 1)) f.subspaceMap f.subspaceMap_basepoint)) :
    Function.Bijective (RelHomotopyGroup.mapHom n f) :=
  MonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (RelHomotopyGroup.iStarHom (n + 1) X A a) (RelHomotopyGroup.jStarHom n X A a)
    (RelHomotopyGroup.bdHom n X A a) (RelHomotopyGroup.iStarHom n X A a)
    (RelHomotopyGroup.iStarHom (n + 1) Y B b) (RelHomotopyGroup.jStarHom n Y B b)
    (RelHomotopyGroup.bdHom n Y B b) (RelHomotopyGroup.iStarHom n Y B b)
    (HomotopyGroup.mapHom f.subspaceMap f.subspaceMap_basepoint)
    (HomotopyGroup.mapHom f.toContinuousMap f.map_basepoint')
    (RelHomotopyGroup.mapHom n f)
    (HomotopyGroup.mapHom f.subspaceMap f.subspaceMap_basepoint)
    (HomotopyGroup.mapHom f.toContinuousMap f.map_basepoint')
    (RelHomotopyGroup.mapHom_comp_iStarHom (n + 1) f).symm
    (RelHomotopyGroup.mapHom_comp_jStarHom n f).symm
    (RelHomotopyGroup.bdHom_comp_mapHom n f)
    (RelHomotopyGroup.mapHom_comp_iStarHom n f).symm
    (RelHomotopyGroup.mulExact_iStarHom_jStarHom n X A a)
    (RelHomotopyGroup.mulExact_jStarHom_bdHom n X A a)
    (RelHomotopyGroup.mulExact_bdHom_iStarHom n X A a)
    (RelHomotopyGroup.mulExact_iStarHom_jStarHom n Y B b)
    (RelHomotopyGroup.mulExact_jStarHom_bdHom n Y B b)
    (RelHomotopyGroup.mulExact_bdHom_iStarHom n Y B b)
    hA2.2 hX2 hA1 hX1.1

/-- **Relative isomorphisms from absolute ones**: if the ambient and subspace maps of a based
pair map induce bijections on all absolute homotopy groups (at the basepoints), the induced
map on relative groups of degree `n + 3 ≥ 3` is bijective (a group isomorphism). -/
theorem mapHom_bijective_of_abs (n : ℕ) (f : BasedPairMap A B a b)
    (hX : ∀ k : ℕ, Function.Bijective
      (HomotopyGroup.map (N := Fin k) f.toContinuousMap f.map_basepoint'))
    (hA : ∀ k : ℕ, Function.Bijective
      (HomotopyGroup.map (N := Fin k) f.subspaceMap f.subspaceMap_basepoint)) :
    Function.Bijective (RelHomotopyGroup.mapHom (n + 1) f) :=
  mapHom_bijective_of_abs_degrees (n + 1) f (hX _) (hX _) (hA _) (hA _)

end FiveLemma

/-! ### Kification -/

section Kification

/-- Universe-general mapping property of kification: a continuous map from a space that is
compactly generated relative to the test universe `u` is continuous into `k Y`. -/
theorem continuous_toKSpace_of {Z : Type w} {Y : Type u} [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] [TopologicalSpace Y] (f : Z → Y) (hf : Continuous f) :
    @Continuous Z (KSpace Y) _ _ f :=
  continuous_from_uCompactlyGeneratedSpace (Y := KSpace Y) f fun S g =>
    continuous_toKSpace_compHaus S ⟨_, hf.comp g.continuous⟩

variable {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

/-- The subspace `A` viewed in the kification `k X` (same underlying set). -/
abbrev kSub (A : Set X) : Set (KSpace X) := A

end Kification

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
