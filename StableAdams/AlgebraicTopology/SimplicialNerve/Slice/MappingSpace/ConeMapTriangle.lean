module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.InverseMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict cone-map triangle

At a strict equality `v ∘ f = u` (`(bMap v).app f = u`), the constant path `(f, const u)` of `H⁺(u, v)`
corresponds under the normal form to the vertex `triσ f` of `Map^R_{Q_d}(u, v)`: the `1`-simplex of
`Q_d` with edge `f` whose cone intervals are the families of `u = v ∘ f`, independently of the
coordinate `t_P` (the strict triangle). Under the `ψ`-map it is the image of the constant path.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin MappingSpace

section Tri

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌}

variable (f : (EnrichedCategory.Hom (V := SSet.{v}) A P) _⦋0⦌) (hf : (bMap K d A P vP).app _ f = uA)

/-- The constant-path map `S⁰₊ → H⁺(u, v)`. -/
noncomputable def triH : SpU.{v} 0 ⟶ Hplus K d A P uA vP := ProductCone.toPt _ ≫ ctPlus f hf

/-- **The strict cone-map triangle**, as a vertex of `Map^R_{Q_d}(u, v)`. -/
noncomputable def triσ : (RM uA vP).obj (op ⦋0⦌) := Ψσ (triH f hf)

lemma fh_triH : fh (triH f hf) = ProductCone.toPt _ ≫ ptW f := by
  rw [fh, triH, Category.assoc, ctPlus, ctPt, pbLift_πV]

lemma Gh_triH : Gh (triH f hf) = ProductCone.toPt _ ≫ ptW uA := by
  have e : triH f hf ≫ πL = ProductCone.toPt _ ≫ ptW (constPath uA) := by
    rw [triH, Category.assoc, ctPlus, ctPt, pbLift_πL]
  rw [Gh, e, ← PW.uncurry_curry (ProductCone.toPt _ ≫ ptW uA)]
  congr 1

end Tri

/-! ### The image of the constant path under `ψ` -/

end SufComma

end StableAdams.SectionedFibrationClassification
