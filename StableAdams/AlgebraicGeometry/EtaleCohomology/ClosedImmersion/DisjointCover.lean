/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.AffineReduction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.FiniteStrictlyHenselian
import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.CoproductGluing
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale sheaves on finite disjoint covers and idempotent decompositions

Let `π i : Z i ⟶ T` be maps of étale `X`-schemes that are monomorphisms on schemes, jointly
surjective, and have pairwise disjoint images (`IsDisjointCover π`).

* **`exists_glue_disjoint`**: sections of a sheaf of sets on the `Z i` glue uniquely to `T`;
* **`ext_disjoint`**, **`exists_glue_disjoint_ab`**: the same for abelian étale sheaves. So
  `F(T) → ∏ F(Z i)` is bijective.

For a ring `R` with complete orthogonal idempotents `e i` and an étale map `h : Spec R ⟶ X`:

* `idemMap R e i : Spec (R ⧸ (1 - e i)) ⟶ Spec R` is an open immersion (`D(e i)`,
  `IsLocalization.Away.quotient_of_isIdempotentElem`);
* **`isDisjointCover_idem`**: these factors form a disjoint cover of `(Spec R, h)`.

This is how the sections of an étale sheaf over `W ×_Y X = Spec (N.P.Ring ⊗[A] B)` split over the
stage factors, in the stalk formula for finite direct images.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X : Scheme.{u}} {ι : Type u} {T : X.Etale} {Z : ι → X.Etale}

/-- **A finite disjoint cover**: monomorphisms of schemes, jointly surjective, with pairwise
disjoint images. -/
structure IsDisjointCover (π : ∀ i, Z i ⟶ T) : Prop where
  mono : ∀ i, Mono (π i).left
  cover : ∀ t : T.left, ∃ (i : ι) (y : (Z i).left), (π i).left y = t
  disj : ∀ i j, i ≠ j → ∀ (y : (Z i).left) (y' : (Z j).left), (π i).left y ≠ (π j).left y'

variable {π : ∀ i, Z i ⟶ T}

lemma IsDisjointCover.isEmpty (h : IsDisjointCover π) {i j : ι} (hij : i ≠ j) {W : X.Etale}
    (a : W ⟶ Z i) (b : W ⟶ Z j) (hab : a ≫ π i = b ≫ π j) : IsEmpty W.left :=
  ⟨fun w => h.disj i j hij (a.left w) (b.left w)
    (congrArg (fun φ : W ⟶ T => φ.left w) hab)⟩

lemma IsDisjointCover.left_injective (h : IsDisjointCover π) (i : ι) {W : X.Etale}
    {a b : W ⟶ Z i} (hab : a ≫ π i = b ≫ π i) : a = b := by
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  have h' := congrArg (fun φ : W ⟶ T => φ.left) hab
  have := h.mono i
  exact (cancel_mono (π i).left).1 h'

lemma IsDisjointCover.mem (h : IsDisjointCover π) :
    Sieve.ofArrows Z π ∈ X.smallEtaleTopology T :=
  (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2 (by
    ext p
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, y, hy⟩ := h.cover p
    exact ⟨i, y, hy⟩)

/-- **Sections of a sheaf of sets glue over a disjoint cover.** -/
theorem exists_glue_disjoint (h : IsDisjointCover π) {G : X.Etaleᵒᵖ ⥤ Type u}
    (hG : Presieve.IsSheaf X.smallEtaleTopology G) (s : ∀ i, G.obj (op (Z i))) :
    ∃! t : G.obj (op T), ∀ i, G.map (π i).op t = s i := by
  have hsh := hG _ h.mem
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hsh
  refine hsh s fun i j W gi gj hgij => ?_
  by_cases hij : i = j
  · subst hij
    rw [h.left_injective i hgij]
  · have := SheafCech.subsingleton_of_isEmpty hG (h.isEmpty hij gi gj hgij)
    exact Subsingleton.elim _ _

lemma isSheaf_forget (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Presieve.IsSheaf X.smallEtaleTopology (F.obj ⋙ forget AddCommGrpCat.{u}) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.isSheaf_comp_of_isSheaf _ _ _ F.property)

/-- **Abelian sections over a disjoint cover are determined by their restrictions.** -/
theorem ext_disjoint (h : IsDisjointCover π) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (s t : F.obj.obj (op T)) (hst : ∀ i, F.obj.map (π i).op s = F.obj.map (π i).op t) :
    s = t := by
  obtain ⟨u, -, hu⟩ := exists_glue_disjoint h (isSheaf_forget F)
    (fun i => (F.obj.map (π i).op t : F.obj.obj (op (Z i))))
  exact (hu s hst).trans (hu t fun _ => rfl).symm

/-- **Abelian sections glue over a disjoint cover.** -/
theorem exists_glue_disjoint_ab (h : IsDisjointCover π)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (σ : ∀ i, F.obj.obj (op (Z i))) :
    ∃ s : F.obj.obj (op T), ∀ i, F.obj.map (π i).op s = σ i := by
  obtain ⟨u, hu, -⟩ := exists_glue_disjoint h (isSheaf_forget F) σ
  exact ⟨u, hu⟩

section Idem

variable [Fintype ι] (R : CommRingCat.{u}) (e : ι → R)

/-- The factor `R ⧸ (1 - e i)`. -/
abbrev idemFac (i : ι) : CommRingCat.{u} := .of (R ⧸ Ideal.span {1 - e i})

/-- The open immersion `Spec (R ⧸ (1 - e i)) ⟶ Spec R`. -/
abbrev idemMap (i : ι) : Spec (idemFac R e i) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

variable {R e}

lemma isOpenImmersion_idemMap (he : CompleteOrthogonalIdempotents e) (i : ι) :
    IsOpenImmersion (idemMap R e i) := by
  have : IsLocalization.Away (e i) (R ⧸ Ideal.span {1 - e i}) :=
    IsLocalization.Away.quotient_of_isIdempotentElem (he.idem i)
  exact IsOpenImmersion.of_isLocalization (e i)

/-- A point of `Spec R` is in the image of the `i`-th factor iff `e i ∉ P`. -/
lemma mem_range_idemMap (he : CompleteOrthogonalIdempotents e) (i : ι) (P : PrimeSpectrum R) :
    (P : Spec R) ∈ Set.range (idemMap R e i) ↔ e i ∉ P.asIdeal := by
  change P ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {1 - e i}))) ↔ _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  change (Ideal.span {1 - e i} : Set R) ⊆ P.asIdeal ↔ _
  rw [SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
  exact one_sub_mem_iff (he.idem i) P.asIdeal

variable (h : Spec R ⟶ X) (hh : Etale h)

include hh in
lemma etale_idemMap_comp (he : CompleteOrthogonalIdempotents e) (i : ι) :
    Etale (idemMap R e i ≫ h) := by
  have := isOpenImmersion_idemMap he i
  have := hh
  exact inferInstance

/-- The `i`-th factor as an étale `X`-scheme. -/
abbrev idemEt (he : CompleteOrthogonalIdempotents e) (i : ι) : X.Etale :=
  etOf (idemMap R e i ≫ h) (etale_idemMap_comp h hh he i)

/-- Its inclusion. -/
abbrev idemInc (he : CompleteOrthogonalIdempotents e) (i : ι) :
    idemEt h hh he i ⟶ etOf h hh :=
  MorphismProperty.Over.homMk (idemMap R e i) rfl

/-- **The idempotent factors form a disjoint cover.** -/
theorem isDisjointCover_idem (he : CompleteOrthogonalIdempotents e) :
    IsDisjointCover (idemInc h hh he) where
  mono i := by
    have := isOpenImmersion_idemMap he i
    exact (inferInstance : Mono (idemMap R e i))
  cover P := by
    let P' : PrimeSpectrum R := P
    by_contra hP
    simp only [not_exists] at hP
    have hmem : ∀ i, e i ∈ P'.asIdeal := fun i => by
      by_contra hi
      obtain ⟨y, hy⟩ := (mem_range_idemMap he i P').2 hi
      exact hP i y hy
    have h1 : (1 : R) ∈ P'.asIdeal := by
      rw [← he.complete]
      exact Ideal.sum_mem _ fun i _ => hmem i
    exact P'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  disj i j hij y y' hyy' := by
    let Q : PrimeSpectrum R := (idemMap R e j) y'
    have hi := (mem_range_idemMap he i ((idemMap R e i) y)).1 ⟨y, rfl⟩
    have hj : e j ∉ Q.asIdeal := (mem_range_idemMap he j Q).1 ⟨y', rfl⟩
    change (idemMap R e i) y = (idemMap R e j) y' at hyy'
    rw [hyy'] at hi
    have h0 : e i * e j ∈ Q.asIdeal := by
      rw [he.ortho hij]; exact Ideal.zero_mem _
    rcases Q.isPrime.mem_or_mem h0 with h' | h'
    · exact hi h'
    · exact hj h'

end Idem

end Constructible

end StableAdams.EtaleHomotopyType
