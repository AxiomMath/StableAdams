module

import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.PathSaturated
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
import StableAdams.Topology.MappingSpace.PathComponents
import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.CompactOpenComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SectionedFibrationClassification.CompCat.SelfEq
open StableAdams.SectionedFibrationClassification.PtTransport (IsBasedHEq)

namespace StableAdams.PLocalPicardGroup.HomotopyExcision
universe u
variable {A : Type u} [TopologicalSpace A] (x : A)

private abbrev locus : Set (MapStar.{u} x x) :=
  {f | ∃ h : Continuous (und x f), IsBasedHEq x ⟨und x f, h⟩}

def hAutToMapStar : C(HAut x, MapStar.{u} x x) :=
  ⟨fun b => (WithGeneratedByTopology.equiv b).val,
    continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv⟩

theorem hAut_mapStar_homotopyGroup_bijective [IsGeneratedBy tests.{u} A] [T2Space A]
    (b : HAut x) (j : ℕ) : Function.Bijective
      (HomotopyGroup.map (N := Fin (j+1)) (hAutToMapStar x) (x := b) rfl) := by
  let e := mapStarHomeomorph x x
  have sat : ∀ p ∈ locus x, pathComponent p ⊆ locus x := by
    intro p hp q hq
    obtain ⟨_,he⟩ := hp
    have joined := Joined.map hq e.continuous
    let P := WithGeneratedByTopology.equiv (e p)
    let Q := WithGeneratedByTopology.equiv (e q)
    have H := (joined_iff_homotopicRel.{u} P Q).mp joined
    exact ⟨Q.val.continuous, isBasedHEq_of_homotopicRel H.symm he⟩
  let z : locus x := WithGeneratedByTopology.equiv b
  let F : C(locus x, MapStar.{u} x x) := ⟨Subtype.val, continuous_subtype_val⟩
  have eqn : HomotopyGroup.map (N := Fin (j+1)) (hAutToMapStar x) (x := b) rfl =
      HomotopyGroup.map F (x := z) rfl ∘ homotopyGroupKifyEquiv (j+1) b := by
    funext v
    induction v using Quotient.inductionOn with | h γ => exact rfl
  rw [eqn]
  exact (pathSaturated_homotopyGroup_bijective _ sat z j).comp (homotopyGroupKifyEquiv (j+1) b).bijective

open StableAdams.ConnectiveComplexKTheory.ContData

theorem sm_mapStar_homotopyGroup_bijective (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) (k j : ℕ)
    (b : SM X k) : Function.Bijective (HomotopyGroup.map (N := Fin (j+1))
      (hAutToMapStar (rpt X k)) (x := b) rfl) :=
  hAut_mapStar_homotopyGroup_bijective _ b j

end StableAdams.PLocalPicardGroup.HomotopyExcision
