module

public import StableAdams.Topology.Homotopy.SerreFibration.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.RealizedHorn
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular complexes of Serre fibrations are sharp Kan fibrations

For an arbitrary continuous map `g : E ⟶ B` of topological spaces (not necessarily a realization):

* `hasLiftingProperty_toTop_horn_of_isSerre`: if `g` is a Serre fibration, it lifts against the realized horn
  inclusions `|Λ[n+1, i]| → |Δ[n+1]|` (the argument of `StableAdams.GammaSpaceHomotopyTheory.Serre.hasLiftingProperty_toTop_horn`,
  which only uses the Serre property of the target map);
* **`rlp_toSSet_of_isSerre`**: `Sing g` is a Kan fibration;
* **`isSharp_toSSet_of_isSerre`**: hence `Sing g` is sharp (`StrictSequentialSpectrumModel.IsSharp`, right properness).
-/

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.Serre

universe u

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

/-- A Serre fibration lifts against realized horn inclusions. -/
theorem hasLiftingProperty_toTop_horn_of_isSerre {E B : TopCat.{u}} (g : E ⟶ B) (hq : IsSerre g.hom) (n : ℕ)
    (i : Fin (n + 2)) : HasLiftingProperty (SSet.toTop.map Λ[n + 1, i].ι) g := by
  set ι := SSet.toTop.map Λ[n + 1, i].ι with hιdef
  have hemb : Topology.IsEmbedding ι :=
    (StableAdams.GammaSpaceHomotopyTheory.ClosedMono.isClosedEmbedding_toTop_map (Λ[n + 1, i].ι)).isEmbedding
  let θ := hemb.toHomeomorph
  have hR : HasRLPSet (Set.range ι) g.hom := by
    refine HasRLPSet.of_homeomorph (stdSimplexHomeo.{u} (n + 1)).symm (fun z => ?_)
      (hq.hasRLPSet_hornSet n i)
    rw [hιdef, range_toTop_horn]
    constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  refine ⟨fun {f b} sq => ?_⟩
  have hw : ∀ x, g (f x) = b (ι x) := fun x => ConcreteCategory.congr_hom sq.w x
  obtain ⟨l, hl, hpl⟩ := hR (f.hom.comp (θ.symm : C(Set.range ι, _))) b.hom (fun s => by
    obtain ⟨_, x, rfl⟩ := s
    have : θ.symm ⟨ι x, ⟨x, rfl⟩⟩ = x := θ.symm_apply_eq.2 (Subtype.ext (by simp [θ]))
    simp [this, hw])
  refine ⟨⟨{ l := TopCat.ofHom l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext x
    have := hl ⟨ι x, ⟨x, rfl⟩⟩
    have h2 : θ.symm ⟨ι x, ⟨x, rfl⟩⟩ = x := θ.symm_apply_eq.2 (Subtype.ext (by simp [θ]))
    simp only [ContinuousMap.comp_apply] at this
    change l (ι x) = f x
    rw [this]
    exact congrArg (fun y => f y) h2
  · ext x
    exact ConcreteCategory.congr_hom (congrArg TopCat.ofHom hpl) x

open SSet.modelCategoryQuillen in
/-- **The singular complex of a Serre fibration is a Kan fibration.** -/
theorem rlp_toSSet_of_isSerre {E B : TopCat.{u}} (g : E ⟶ B) (hq : IsSerre g.hom) :
    J.rlp (TopCat.toSSet.map g) := by
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  exact (sSetTopAdj.hasLiftingProperty_iff _ _).1 (hasLiftingProperty_toTop_horn_of_isSerre g hq n i)

/-- **The singular complex of a Serre fibration is sharp.** -/
theorem isSharp_toSSet_of_isSerre {E B : TopCat.{u}} (g : E ⟶ B) (hq : IsSerre g.hom) :
    StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.IsSharp (TopCat.toSSet.map g) :=
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp.isSharp_of_kanFibration _ (rlp_toSSet_of_isSerre g hq)

end StableAdams.SectionedFibrationClassification.CBar
