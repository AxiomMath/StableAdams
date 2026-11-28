module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.SimplicialEnrichment
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite cone conventions: the remaining clauses

* `BSpecial`: the full simplicial category of special BF-bifibrant reduced diagrams (hom objects
  literally `𝓜`), locally Kan by BF SM7;
* a BF-fibrant diagram has Kan values (via the BF fibration ⇒ objectwise fibration implication);
* the basepoint of `L P` is the constant zero path; every value at `0₊` is the point;
* the cospan indexing complex: the union of the edges `{0, 2}` and `{1, 2}` of `Δ[2]`;
* enriched strict families of maps of cospans (parameter `K`) and source families
  `T' ⊗ K → T`, with composition by the diagonal of a common parameter and point-parameter
  identities; composition is associative and unital.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory HomotopicalAlgebra
  MorphismProperty SimplicialCategory

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal

open StableAdams.SectionedFibrationClassification.BFGamma PtSSet

attribute [local instance] bfModel

/-! ### The full simplicial category of special bifibrant objects -/

/-- Special BF-bifibrant reduced diagrams. -/
def specialBifibrant : ObjectProperty GammaSpace.{u} :=
  fun A => A.IsSpecial ∧ IsCofibrant A ∧ IsFibrant A

/-- **`𝓑`: the full simplicial category of special BF-bifibrant objects.** -/
abbrev BSpecial := SimplicialModelFunctionComplex.SimplicialFull GammaSpace.{u} specialBifibrant

/-- The hom objects of `𝓑` are literally the natural-transformation complexes. -/
lemma BSpecial_hom (A B : BSpecial.{u}) : (A ⟶[SSet.{u}] B) = mapC A.obj B.obj := rfl

/-! ### Kan values -/

/-! ### The basepoint of `L P` and values at `0₊` -/

/-! ### The cospan indexing complex -/

/-! ### Enriched strict families of maps of cospans -/

/-- **A source family**: an actual map `T' ⊗ K → T`. -/
abbrev SourceFamily (T' T : GammaSpace.{u}) (K : SSet.{u}) := tensObj T' K ⟶ T

variable {X Y Z X' Y' Z' X'' Y'' Z'' : GammaSpace.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
  {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''} {K : SSet.{u}}

/-! ### The record -/

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal
