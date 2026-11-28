module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Essential surjectivity by actual enriched homotopy equivalences

For objectwise Kan `Y`, factor `∅ → Y` as a projective cofibration followed by a projective trivial fibration
`q : Q Y → Y`. Then `R_B q` lifts against every monomorphism over `N B` (adjunction + `L_B` sends monomorphisms
to projective cofibrations), so there is `v : R_B Y → R_B Q Y` with `(R_B q) v = 1`, and a simplicial homotopy
`R_B Q Y × Δ[1] → R_B Q Y` over `N B` from `1` to `v (R_B q)` lying over the constant homotopy at `R_B q`
(a 1-simplex of `Map_{N B}(R_B Q Y, R_B Q Y)` over the degenerate edge at `R_B q`). Moreover
`Map_{N B}(E, R_B q)` is an actual trivial Kan fibration for every `E`.
-/

open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory SSet.modelCategoryQuillen Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification

namespace MapInv

open SSet RelNerve MapPathT

variable {B : Type u} [SmallCategory B]

/-! ### Maps out of `E × ∂Δ[1]` -/

section Bd

variable {X : SSet.{u}}

lemma cV2_comp {K Z : SSet.{u}} (f₀ f₁ : K ⟶ X) (g : X ⟶ Z) : cV2 f₀ f₁ ≫ g = cV2 (f₀ ≫ g) (f₁ ≫ g) := by
  ext U sk
  change g.app U (if (stdSimplex.objEquiv sk.1.1).toOrderHom 0 = 0 then f₀.app U sk.2 else f₁.app U sk.2) =
    (if (stdSimplex.objEquiv sk.1.1).toOrderHom 0 = 0 then g.app U (f₀.app U sk.2) else g.app U (f₁.app U sk.2))
  split_ifs <;> rfl

lemma cV2_self {K : SSet.{u}} (f : K ⟶ X) : cV2 f f = snd _ _ ≫ f := by
  ext U sk
  change (if (stdSimplex.objEquiv sk.1.1).toOrderHom 0 = 0 then f.app U sk.2 else f.app U sk.2) = f.app U sk.2
  exact ite_self _

/-- The vertex `e` of `Δ[1]`. -/
noncomputable def vtx (e : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)

/-- The map `E × ∂Δ[1] → X` given by `f₀` over the vertex `0` and `f₁` over the vertex `1`. -/
noncomputable def bdDesc {E : SSet.{u}} (f₀ f₁ : E ⟶ X) :
    E ⊗ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X :=
  (β_ _ _).hom ≫ cV2 f₀ f₁

lemma bdDesc_comp {E Z : SSet.{u}} (f₀ f₁ : E ⟶ X) (g : X ⟶ Z) : bdDesc f₀ f₁ ≫ g = bdDesc (f₀ ≫ g) (f₁ ≫ g) := by
  rw [bdDesc, Category.assoc, cV2_comp, bdDesc]

lemma bdDesc_self {E : SSet.{u}} (f : E ⟶ X) :
    bdDesc f f = (E ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ fst _ _ ≫ f := by
  rw [bdDesc, cV2_self, ← Category.assoc, braiding_hom_snd, ← Category.assoc, whiskerLeft_fst]

lemma lift_vtx_bdDesc {E : SSet.{u}} (f₀ f₁ : E ⟶ X) (H : E ⊗ Δ[1] ⟶ X)
    (hH : (E ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ H = bdDesc f₀ f₁) :
    lift (𝟙 E) (SSet.const (vtx 0)) ≫ H = f₀ ∧ lift (𝟙 E) (SSet.const (vtx 1)) ≫ H = f₁ := by
  have key : ∀ e : Fin 2, lift (𝟙 E) (SSet.const (vtx e)) =
      lift (𝟙 E) (SSet.const (bdV e)) ≫ (E ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := fun e => by
    rw [lift_whiskerLeft, SSet.const_comp]
    rfl
  refine ⟨?_, ?_⟩
  · rw [key, Category.assoc, hH, bdDesc, ← Category.assoc, lift_braiding_hom, cV2_bdV0]
  · rw [key, Category.assoc, hH, bdDesc, ← Category.assoc, lift_braiding_hom, cV2_bdV1]

lemma mono_whiskerLeft' (A : SSet.{u}) {K L : SSet.{u}} (g : K ⟶ L) [Mono g] : Mono (A ◁ g) :=
  ⟨fun a b h => by
    apply CartesianMonoidalCategory.hom_ext
    · have := congrArg (· ≫ fst A L) h
      simpa [whiskerLeft_fst] using this
    · rw [← cancel_mono g]
      have := congrArg (· ≫ snd A L) h
      simpa using this⟩

end Bd

/-! ### `R_B` of a projective trivial fibration lifts against monomorphisms -/

end MapInv

end StableAdams.SectionedFibrationClassification
