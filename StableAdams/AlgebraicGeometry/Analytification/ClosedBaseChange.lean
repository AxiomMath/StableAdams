/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.BaseChange
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChangeSquare
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closed base change for complex points

Let `R → B` be a map of complex algebras and `I ⊆ R` an ideal. The complex points form the square
```
AffPt(B ⧸ I·B) --g'--> AffPt(R ⧸ I)
      |f'                  |f
   AffPt B ------g------> AffPt R
```
with closed embeddings `f`, `f'`.

* `ptHom`: complex points of a `ℂ`-algebra map, in `TopCat`;
* `closedSq`: the square commutes;
* `isFiniteClosed_of_isClosedEmbedding`: closed embeddings are finite-closed (FA-A);
* `bcFib_bijective_closedSq`: the fibre reindexing is bijective, by `range_comap_quot_map`;
* **`isIso_bc_closedSq`**: the FA-B base-change morphism `g^* f_* F ⟶ f'_* g'^* F` is an isomorphism for every
  abelian sheaf `F` on `AffPt(R ⧸ I)`.

So pulling a class of `i_* F` back along an étale neighbourhood `Pt(B) → Pt(R)` of the base gives the class of
`i'_* (g'^* F)` on the closed part `Pt(B ⧸ I·B)`, which is the étale neighbourhood of the bad locus. This
is the sheaf-level transport of base-local killing from the bad locus to the base.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- Complex points of a `ℂ`-algebra map, in `TopCat`. -/
def ptHom {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D] (φ : C →ₐ[ℂ] D) :
    TopCat.of (AffPt D) ⟶ TopCat.of (AffPt C) :=
  TopCat.ofHom ⟨AffPt.comap φ, AffPt.continuous_comap φ⟩

/-- **Closed embeddings are finite-closed.** -/
theorem isFiniteClosed_of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsClosedEmbedding f) : IsFiniteClosed f where
  isClosedMap := hf.isClosedMap
  fibreSeparated := fun _ _ h hne => absurd (hf.injective h) hne
  finite_fib y := by
    have : Subsingleton (Fib f y) := ⟨fun a b => Subtype.ext (hf.injective (a.2.trans b.2.symm))⟩
    infer_instance

variable {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B] [Algebra R B] [IsScalarTower ℂ R B]
  (I : Ideal R)

/-- The map of quotients `R ⧸ I → B ⧸ I·B`. -/
abbrev quotMapB : R ⧸ I →ₐ[ℂ] B ⧸ I.map (algebraMap R B) :=
  Ideal.quotientMapₐ (I.map (algebraMap R B)) (IsScalarTower.toAlgHom ℂ R B) Ideal.le_comap_map

/-- **The closed base-change square of complex points commutes.** -/
theorem closedSq :
    ptHom (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap R B))) ≫ ptHom (IsScalarTower.toAlgHom ℂ R B) =
      ptHom (quotMapB I) ≫ ptHom (Ideal.Quotient.mkₐ ℂ I) := by
  ext χ r
  rfl

lemma isClosedEmbedding_ptHom_mk {C : Type} [CommRing C] [Algebra ℂ C] (J : Ideal C) :
    IsClosedEmbedding (ptHom (Ideal.Quotient.mkₐ ℂ J)) :=
  (AffPt.isClosedEmbedding_comap _ Ideal.Quotient.mk_surjective).1

/-- **The fibre reindexing of the closed square is bijective.** -/
theorem bcFib_bijective_closedSq (y' : AffPt B) : Function.Bijective (bcFib (closedSq (B := B) I) y') := by
  constructor
  · intro a b _
    exact Subtype.ext ((isClosedEmbedding_ptHom_mk (I.map (algebraMap R B))).injective (a.2.trans b.2.symm))
  · intro x
    have hx : AffPt.comap (IsScalarTower.toAlgHom ℂ R B) y' ∈
        Set.range (AffPt.comap (Ideal.Quotient.mkₐ ℂ I)) := ⟨x.1, x.2⟩
    rw [← Set.mem_preimage, ← range_comap_quot_map] at hx
    obtain ⟨z, hz⟩ := hx
    refine ⟨⟨z, hz⟩, Subtype.ext ((isClosedEmbedding_ptHom_mk I).injective ?_)⟩
    exact (bcFib (closedSq (B := B) I) y' ⟨z, hz⟩).2.trans x.2.symm

/-- **Closed base change.** The FA-B base-change morphism `g^* f_* F ⟶ f'_* g'^* F` of the closed square of
complex points is an isomorphism. -/
theorem isIso_bc_closedSq (F : OSh (TopCat.of (AffPt (R ⧸ I)))) : IsIso ((bc (closedSq (B := B) I)).app F) :=
  isIso_bc_app (closedSq (B := B) I) (isFiniteClosed_of_isClosedEmbedding (isClosedEmbedding_ptHom_mk I))
    (isFiniteClosed_of_isClosedEmbedding (isClosedEmbedding_ptHom_mk (I.map (algebraMap R B))))
    (bcFib_bijective_closedSq I) F

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
