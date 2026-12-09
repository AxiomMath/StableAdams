module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Embeddings followed by projections of rigid sections

For rigid sections `X : RigS G` and pointed subsets `U`, `V` of `𝐧`, `RigSIdem.emb_proj'` computes
the composite `ι_U ≫ r_V` of the embedding of the section at `U` with the split projection onto the
section at `V`: it is the rigid map `U ⟶ V` of `𝓕(𝐧)` with support `U ∩ V`. `interRS U V` is the
intersection of pointed subsets.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

universe u

/-- The intersection of pointed subsets. -/
abbrev interRS {n : ℕ} (U V : RS n) : RS n := ⟨U.carrier ∩ V.carrier, Finset.mem_inter.2 ⟨U.base_mem, V.base_mem⟩⟩

namespace RigSIdem

variable {G : GradedGamma.{u}} (X : RigS G)

/-- `ι_U ≫ r_V` is the rigid map `U → V` with support `U ∩ V`. -/
theorem emb_proj' (n : ℕ) (I : Vec n) (U V : RS n) :
    X.emb n I U ≫ X.proj n I V =
      (X.sec n I).map (⟨U.carrier ∩ V.carrier, Finset.mem_inter.2 ⟨U.base_mem, V.base_mem⟩,
        Finset.inter_subset_left, Finset.inter_subset_right⟩ : U ⟶ V) := by
  rw [RigS.proj, ← Category.assoc, RigS.emb_fullInv, ← Functor.map_comp]
  congr 1

end RigSIdem

end StableAdams.ArithmeticFractureSquare.RigidReedyU
