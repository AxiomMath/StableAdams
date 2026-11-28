/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.FiniteDecomposition
import StableAdams.RingTheory.Henselian.FiniteLocal
import StableAdams.AlgebraicGeometry.Morphisms.EtaleSectionHenselian
import StableAdams.RingTheory.Henselian.StrictHenselization.ResidueField
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale surjections onto finite schemes over a strictly henselian base have sections

Let `R` be a henselian local ring whose residue field `k` is separably closed and perfect (for instance of
characteristic zero), and let `B` be a finite `R`-algebra. Every étale surjection `U ⟶ Spec B` has a section
(`exists_section_of_finite`).

* `isLocalHom_algebraMap_of_finite`: `R → B` is local for `B` local and finite over `R`;
* `isSepClosed_residueField_of_finite`: the residue field of such a `B` is finite, hence (since `k` is perfect)
  separable, over `k`, so it equals `k` and is separably closed;
* `exists_section_of_finite`: `Spec B = ∐ Spec B_i` with `B_i` strictly henselian local (`exists_decomposition`,
  `henselianLocalRing_of_finite`), so sections exist on each factor (`exists_section_of_strictlyHenselian`) and
  glue (`exists_section_sigma`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {R : Type} [CommRing R] [HenselianLocalRing R]

/-- A local ring finite over a local ring is a local algebra. -/
lemma isLocalHom_algebraMap_of_finite (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B]
    [IsLocalRing B] : IsLocalHom (algebraMap R B) := by
  refine ⟨fun r hr => ?_⟩
  by_contra hnu
  have hm : algebraMap R B r ∈ maximalIdeal B :=
    map_maximalIdeal_le (maximalIdeal B) (Ideal.mem_map_of_mem _ hnu)
  exact hm hr

/-- **The residue field of a local ring finite over a strictly henselian ring with perfect residue field is
separably closed.** -/
theorem isSepClosed_residueField_of_finite [IsSepClosed (ResidueField R)] [PerfectField (ResidueField R)]
    (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [IsLocalRing B] :
    IsSepClosed (ResidueField B) := by
  have := isLocalHom_algebraMap_of_finite (R := R) B
  have hs : Function.Surjective (algebraMap (ResidueField R) (ResidueField B)) :=
    IsSepClosed.algebraMap_surjective (ResidueField R) (ResidueField B)
  let E : ResidueField R ≃+* ResidueField B :=
    RingEquiv.ofBijective (algebraMap (ResidueField R) (ResidueField B))
      ⟨(algebraMap (ResidueField R) (ResidueField B)).injective, hs⟩
  exact StrictHenselization.isSepClosed_of_ringEquiv E

/-- **Étale surjections onto a finite scheme over a strictly henselian local ring have sections.** -/
theorem exists_section_of_finite [IsSepClosed (ResidueField R)] [PerfectField (ResidueField R)]
    (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] {U : Scheme.{0}} (p : U ⟶ Spec (.of B))
    [Etale p] [Surjective p] : ∃ r : Spec (.of B) ⟶ U, r ≫ p = 𝟙 _ := by
  obtain ⟨m, e, he, hloc⟩ := exists_decomposition R B
  let Bi : Fin m → CommRingCat.{0} := fun i => .of (B ⧸ Ideal.span {1 - e i})
  have hT : ∀ i {V : Scheme.{0}} (q : V ⟶ Spec (Bi i)) [Etale q] [Surjective q],
      ∃ r : Spec (Bi i) ⟶ V, r ≫ q = 𝟙 _ := by
    intro i V q _ _
    have : IsLocalRing (B ⧸ Ideal.span {1 - e i}) := hloc i
    have : Module.Finite R (B ⧸ Ideal.span {1 - e i}) := finite_quotient B _
    have : HenselianLocalRing (B ⧸ Ideal.span {1 - e i}) :=
      henselianLocalRing_of_finite (R := R) (B ⧸ Ideal.span {1 - e i})
    have : IsSepClosed (ResidueField (B ⧸ Ideal.span {1 - e i})) :=
      isSepClosed_residueField_of_finite (R := R) (B ⧸ Ideal.span {1 - e i})
    exact exists_section_of_strictlyHenselian (B ⧸ Ideal.span {1 - e i}) q
  let φ : CommRingCat.of B ⟶ CommRingCat.of (∀ i, Bi i) :=
    CommRingCat.ofHom (RingHom.pi fun i => Ideal.Quotient.mk (Ideal.span {1 - e i}))
  have : IsIso φ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact he.bijective_pi
  let E : (∐ fun i => Spec (Bi i)) ≅ Spec (.of B) := asIso (sigmaSpec Bi) ≪≫ asIso (Spec.map φ)
  obtain ⟨r', hr'⟩ := exists_section_sigma _ hT (p ≫ E.inv)
  refine ⟨E.inv ≫ r', ?_⟩
  have h1 : r' ≫ p = E.hom := by
    rw [← Category.comp_id (r' ≫ p), ← E.inv_hom_id, ← Category.assoc, Category.assoc r', hr',
      Category.id_comp]
  rw [Category.assoc, h1, E.inv_hom_id]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
