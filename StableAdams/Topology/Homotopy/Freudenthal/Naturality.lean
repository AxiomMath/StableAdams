module

public import StableAdams.Topology.Homotopy.Freudenthal.PoleCoverSuspension
import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
import all TauCeti.Topology.Homotopy.GenLoop.Map
import all TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.ContractibleAmbient
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.ContractibleSubspace
import StableAdams.Topology.Homotopy.Suspension.UpperPoleContraction
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory StableAdams.SuspendedPowerMapDegree StableAdams.ArithmeticFractureSquare.SuspensionSmash TauCeti
open StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.PLocalPicardGroup.HomotopyExcision
noncomputable section

universe u
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y,Z))
  (c : openEquator (G := Y))

private def upperMap : C(upperPoleNeighborhood (G := Y), upperPoleNeighborhood (G := Z)) :=
  let h : Set.MapsTo (suspLabelMap f) upperPoleNeighborhood upperPoleNeighborhood := by
    intro x hx
    change x ∈ suspLabelMap f ⁻¹' upperPoleNeighborhood
    rw [suspLabelMap_upper_preimage]
    exact hx
  ⟨h.restrict _ _ _, (continuous_suspLabelMap f.continuous).restrict h⟩

private def lowerMap : C(lowerPoleNeighborhood (G := Y), lowerPoleNeighborhood (G := Z)) :=
  let h : Set.MapsTo (suspLabelMap f) lowerPoleNeighborhood lowerPoleNeighborhood := by
    intro x hx
    change x ∈ suspLabelMap f ⁻¹' lowerPoleNeighborhood
    rw [suspLabelMap_lower_preimage]
    exact hx
  ⟨h.restrict _ _ _, (continuous_suspLabelMap f.continuous).restrict h⟩

private def equatorMap : C(openEquator (G := Y), openEquator (G := Z)) :=
  ⟨openEquatorLabelMap f, ((continuous_suspLabelMap f.continuous).comp continuous_subtype_val).subtype_mk _⟩

private def upperPairMap : srcPair upperPoleNeighborhood lowerPoleNeighborhood c ⟶
    srcPair upperPoleNeighborhood lowerPoleNeighborhood (openEquatorLabelMap f c) :=
  ⟨TopPair.ofHom (TopCat.ofHom (upperMap f)) (TopCat.ofHom (equatorMap f)) (by ext; rfl), rfl⟩

private def lowerPairMap : tgtPair upperPoleNeighborhood lowerPoleNeighborhood c ⟶
    tgtPair upperPoleNeighborhood lowerPoleNeighborhood (openEquatorLabelMap f c) :=
  ⟨TopPair.ofHom (TopCat.ofHom ⟨suspLabelMap f, continuous_suspLabelMap f.continuous⟩)
    (TopCat.ofHom (lowerMap f)) (by ext; rfl), rfl⟩

private theorem incl_square (j : ℕ)
    (p : RelHomotopyGroup (Fin j) (srcPair upperPoleNeighborhood lowerPoleNeighborhood c)) :
    RelHomotopyGroup.map (inclHom _ _ (openEquatorLabelMap f c)) (RelHomotopyGroup.map (upperPairMap f c) p) =
      RelHomotopyGroup.map (lowerPairMap f c) (RelHomotopyGroup.map (inclHom _ _ c) p) := by
  obtain ⟨p,rfl⟩ := RelHomotopyGroup.mk_surjective p
  apply congrArg RelHomotopyGroup.mk
  exact RelGenLoop.ext fun _ => rfl

private theorem equator_natural (j : ℕ) (x : HomotopyGroup (Fin j) (openEquator (G := Y)) c) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f (openEquatorHomotopyEquiv_label_natural f c).symm
        (homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv c j x) =
      homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv (openEquatorLabelMap f c) j
        (HomotopyGroup.map (equatorMap f) rfl x) := by
  induction x using Quotient.inductionOn with | h γ => ?_
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  exact (openEquatorHomotopyEquiv_label_natural f (γ.val t)).symm

theorem poleCoverSuspension_natural (j : ℕ)
    (x : HomotopyGroup (Fin j) Y (openEquatorHomotopyEquiv.toFun c)) :
    poleCoverSuspension (openEquatorLabelMap f c) j
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f (openEquatorHomotopyEquiv_label_natural f c).symm x) =
      HomotopyGroup.map (⟨suspLabelMap f, continuous_suspLabelMap f.continuous⟩ : C(Susp Y, Susp Z))
        (y := (openEquatorLabelMap f c).val) rfl (poleCoverSuspension c j x) := by
  let : One Y := ⟨openEquatorHomotopyEquiv.toFun c⟩
  let P := srcPair upperPoleNeighborhood lowerPoleNeighborhood c
  let Q := tgtPair upperPoleNeighborhood lowerPoleNeighborhood c
  obtain ⟨a,rfl⟩ := (homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv c j).surjective x
  obtain ⟨u,rfl⟩ := (@boundary_bijective_of_contractible_ambient P
    (contractible_upperPoleNeighborhood (G := Y)) j).2 a
  obtain ⟨v,hv⟩ := (@ofHomotopyGroup_bijective_of_contractible_subspace Q
    (contractible_lowerPoleNeighborhood (G := Y)) j).2 (RelHomotopyGroup.map (inclHom _ _ c) u)
  let F : C(Susp Y, Susp Z) := ⟨suspLabelMap f, continuous_suspLabelMap f.continuous⟩
  have hb := RelHomotopyGroup.boundary_map (upperPairMap f c) u
  have hinput := (equator_natural f c j (RelHomotopyGroup.boundary u)).trans
    (congrArg (homotopyEquivHomotopyGroupEquiv openEquatorHomotopyEquiv (openEquatorLabelMap f c) j) hb.symm)
  have hfill := ((RelHomotopyGroup.map_ofHomotopyGroup (lowerPairMap f c) v).symm.trans
    (congrArg (RelHomotopyGroup.map (lowerPairMap f c)) hv)).trans (incl_square f c j u).symm
  refine (congrArg (poleCoverSuspension (openEquatorLabelMap f c) j) hinput).trans ?_
  refine (poleCoverSuspension_of_filling _ j _ _ hfill).trans ?_
  rw [poleCoverSuspension_of_filling c j u v hv]
  exact (HomotopyGroup.map_congrEquiv F rfl (finSuccEquiv j).symm v).symm

end
end StableAdams.PLocalPicardGroup.HomotopyExcision
