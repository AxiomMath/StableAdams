module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.DegreewiseEquiv
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.ForwardMapNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive normal form of a suffix comma

**`Map^R_{Q_d}(u, v) ≅ R_{S₊} H⁺(u, v)`** as simplicial sets (`rmIso`): the degreewise bijection
`Φσ`/`Ψσ` commutes with every ordinal operator (`Φσ_map`), including degeneracies and collapsed
initial blocks, for every finite face complex `K` (including `K = ⊥`), with objects in `Type u` and hom
simplicial sets in `SSet.{v}`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin MappingSpace

section Iso

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}

variable (uA : (G K d A) _⦋0⦌) (vP : (G K d P) _⦋0⦌)

/-- **The positive normal form** `Map^R_{Q_d}(u, v) ≅ R_{S₊} H⁺(u, v)`, an isomorphism of simplicial sets. -/
noncomputable def rmIso : RM uA vP ≅ RS.{v, u} (Hplus K d A P uA vP) :=
  NatIso.ofComponents (fun U => (rmEquiv uA vP U).toIso) (fun {U V} θ => by
    ext σ
    exact ULift.ext (Φσ_map θ.unop σ))

variable {uA vP}

lemma rmIso_hom_app {U : SimplexCategoryᵒᵖ} (σ : (RM uA vP).obj U) :
    ((rmIso uA vP).hom.app U σ).down = Φσ (n := U.unop.len) σ := rfl

lemma rmIso_inv_app {U : SimplexCategoryᵒᵖ} (g : (RS.{v, u} (Hplus K d A P uA vP)).obj U) :
    (rmIso uA vP).inv.app U g = Ψσ (n := U.unop.len) g.down := rfl

end Iso

end SufComma

end StableAdams.SectionedFibrationClassification
