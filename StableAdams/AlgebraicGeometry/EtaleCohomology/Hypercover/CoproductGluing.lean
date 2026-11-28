module

public import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.ConstantSheafSections

@[expose] public section

/-!
# Sections of étale sheaves over the empty scheme

`subsingleton_of_isEmpty`: a sheaf of sets on the small étale site of `X` has at most one section
over an object whose underlying scheme is empty.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {X : Scheme.{u}} {ι : Type u} (V : ι → X.Etale)

variable {V}

/-- A sheaf of sets has at most one section over the empty scheme. -/
lemma subsingleton_of_isEmpty {G : X.Etaleᵒᵖ ⥤ Type u} (hG : Presieve.IsSheaf X.smallEtaleTopology G)
    {Z : X.Etale} (hZ : IsEmpty Z.left) : Subsingleton (G.obj (op Z)) := by
  have hbot : (⊥ : Sieve Z) ∈ X.smallEtaleTopology Z := mem_of_points _ fun p => hZ.elim p
  refine ⟨fun s t => (hG _ hbot).isSeparatedFor.ext fun W g hg => ?_⟩
  exact absurd hg (by simp)

end SheafCech

end StableAdams.EtaleHomotopyType
