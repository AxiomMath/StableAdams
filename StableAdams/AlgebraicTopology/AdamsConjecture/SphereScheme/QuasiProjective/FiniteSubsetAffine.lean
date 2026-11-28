module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.DegreeComponents
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.PrincipalPieces
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.LocallyOfFiniteType
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite subsets of paper schemes lie in affine opens

* `PrimeSpectrum.exists_basicOpen_finset` (prime avoidance): finitely many points of an open set
  of `Spec R` lie in one basic open contained in it.
* `FinAffine X`: every finite set of points of `X` lies in an affine open. It holds for open
  subschemes of affine schemes (`finAffine_of_isOpenImmersion`), is invariant under isomorphism
  (`FinAffine.of_iso`), and is closed under finite disjoint unions (`finAffine_sigma`,
  `finAffine_coprod`): the union of the affine neighbourhoods in the components is the range of the
  open immersion `∐ Uᵢ → ∐ Xᵢ` from an affine scheme, hence an affine open.
* `IsFinCoprod.finAffine`, `IsFinCoprod.locallyOfFiniteType`: every finite coproduct of paper pieces
  over an affine base (`IsPrincipalPiece`: an open subscheme of an affine space `𝔸^m_B`) has the
  finite-affine property and is locally of finite type.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

/-! ### Prime avoidance -/

theorem PrimeSpectrum.exists_basicOpen_finset {R : Type*} [CommRing R] {V : Set (PrimeSpectrum R)} (hV : IsOpen V)
    (s : Finset (PrimeSpectrum R)) (hs : ∀ x ∈ s, x ∈ V) :
    ∃ f : R, (∀ x ∈ s, x ∈ PrimeSpectrum.basicOpen f) ∧ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ V := by
  classical
  let I := PrimeSpectrum.vanishingIdeal Vᶜ
  have hZ : PrimeSpectrum.zeroLocus (I : Set R) = Vᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hV.isClosed_compl.closure_eq]
  have key : ∃ f ∈ I, ∀ x ∈ s, f ∉ x.asIdeal := by
    by_contra hne
    push Not at hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · obtain ⟨x, hx, -⟩ := hne 0 I.zero_mem
      exact absurd hx (Finset.notMem_empty _)
    have hsub : (I : Set R) ⊆ ⋃ x ∈ (↑s : Set (PrimeSpectrum R)), (x.asIdeal : Set R) := fun f hf => by
      obtain ⟨x, hx, hfx⟩ := hne f hf
      exact Set.mem_biUnion hx hfx
    obtain ⟨x, hx, hIx⟩ := (Ideal.subset_union_prime (f := fun x : PrimeSpectrum R => x.asIdeal) a a
      (fun i _ _ _ => i.isPrime)).1 hsub
    have : x ∈ PrimeSpectrum.zeroLocus (I : Set R) := hIx
    rw [hZ] at this
    exact this (hs x hx)
  obtain ⟨f, hfI, hfs⟩ := key
  refine ⟨f, fun x hx => hfs x hx, fun y hy => ?_⟩
  by_contra hyV
  have : y ∈ PrimeSpectrum.zeroLocus (I : Set R) := by rw [hZ]; exact hyV
  exact hy (this hfI)

/-! ### The finite-affine property -/

/-- Every finite set of points lies in an affine open. -/
def FinAffine (X : Scheme.{0}) : Prop := ∀ s : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U

/-- In an affine scheme, finitely many points of an open set lie in one basic open inside it. -/
theorem exists_basicOpen_finset_of_isAffine {Y : Scheme.{0}} [IsAffine Y] (V : Y.Opens) (s : Finset Y)
    (hs : ∀ x ∈ s, x ∈ V) : ∃ f : Γ(Y, ⊤), (∀ x ∈ s, x ∈ Y.basicOpen f) ∧ Y.basicOpen f ≤ V := by
  classical
  let e := Y.isoSpec
  have hV : IsOpen (e.inv.base ⁻¹' (V : Set Y)) := V.2.preimage e.inv.continuous
  obtain ⟨f, hf1, hf2⟩ := PrimeSpectrum.exists_basicOpen_finset hV (s.image e.hom.base) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    show e.inv.base (e.hom.base y) ∈ V
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; exact hs y hy)
  have hpre : ∀ y : Y, y ∈ Y.basicOpen f ↔ e.hom.base y ∈ PrimeSpectrum.basicOpen f := fun y => by
    rw [← Scheme.toSpecΓ_preimage_basicOpen]; rfl
  refine ⟨f, fun x hx => (hpre x).2 (hf1 _ (Finset.mem_image_of_mem _ hx)), fun y hy => ?_⟩
  have := hf2 ((hpre y).1 hy)
  change e.inv.base (e.hom.base y) ∈ V at this
  rwa [← Scheme.Hom.comp_apply, e.hom_inv_id] at this

/-- An open subscheme of an affine scheme has the finite-affine property. -/
theorem finAffine_of_isOpenImmersion {X Y : Scheme.{0}} [IsAffine Y] (j : X ⟶ Y) [IsOpenImmersion j] :
    FinAffine X := by
  classical
  intro s
  obtain ⟨f, hf1, hf2⟩ := exists_basicOpen_finset_of_isAffine j.opensRange (s.image j.base) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨y, rfl⟩)
  exact ⟨j ⁻¹ᵁ Y.basicOpen f, ((isAffineOpen_top Y).basicOpen f).preimage_of_isOpenImmersion j hf2,
    fun x hx => hf1 _ (Finset.mem_image_of_mem _ hx)⟩

theorem FinAffine.of_iso {X Y : Scheme.{0}} (e : X ≅ Y) (h : FinAffine Y) : FinAffine X := by
  classical
  intro s
  obtain ⟨V, hV, hs⟩ := h (s.image e.hom.base)
  exact ⟨e.hom ⁻¹ᵁ V, hV.preimage_of_isIso e.hom, fun x hx => hs _ (Finset.mem_image_of_mem _ hx)⟩

/-- **Finite disjoint unions**: the union of affine neighbourhoods in the components is the range of
the open immersion `∐ Uᵢ → ∐ Xᵢ` from an affine scheme. -/
theorem finAffine_sigma {ι : Type} [Finite ι] (X : ι → Scheme.{0}) (h : ∀ i, FinAffine (X i)) :
    FinAffine (∐ X) := by
  classical
  intro s
  have hinj : ∀ i, Function.Injective (Sigma.ι X i).base := fun i => (Sigma.ι X i).isOpenEmbedding.injective
  choose U hU hs using fun i => h i (s.preimage (Sigma.ι X i).base (hinj i).injOn)
  have : ∀ i, IsAffine (U i : Scheme.{0}) := fun i => hU i
  let α : ∀ i, (U i : Scheme.{0}) ⟶ ∐ X := fun i => (U i).ι ≫ Sigma.ι X i
  have : IsOpenImmersion (Sigma.desc α) := by
    refine isOpenImmersion_sigmaDesc _ _ fun i j hij => ?_
    have h1 : Set.range (α i) ⊆ Set.range (Sigma.ι X i) := by
      rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩
    have h2 : Set.range (α j) ⊆ Set.range (Sigma.ι X j) := by
      rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩
    have hd := disjoint_iff.1 (disjoint_opensRange_sigmaι X i j hij)
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    have hx : x ∈ (Sigma.ι X i).opensRange ⊓ (Sigma.ι X j).opensRange := ⟨h1 hxi, h2 hxj⟩
    rw [hd] at hx
    exact hx
  refine ⟨(Sigma.desc α).opensRange, isAffineOpen_opensRange _, fun x hx => ?_⟩
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk X).surjective x
  rw [sigmaMk_mk] at hx ⊢
  have hy : y ∈ U i := hs i y (Finset.mem_preimage.2 hx)
  obtain ⟨y', rfl⟩ : y ∈ Set.range (U i).ι := by rw [Scheme.Opens.range_ι]; exact hy
  refine ⟨Sigma.ι (fun i => (U i : Scheme.{0})) i y', ?_⟩
  change (Sigma.ι (fun i => (U i : Scheme.{0})) i ≫ Sigma.desc α).base y' = _
  rw [Sigma.ι_desc]
  rfl

theorem finAffine_coprod {X Y : Scheme.{0}} (hX : FinAffine X) (hY : FinAffine Y) : FinAffine (X ⨿ Y) :=
  FinAffine.of_iso (coprodIsoSigma X Y) (finAffine_sigma _ (by rintro ⟨⟨⟩⟩; exacts [hX, hY]))

/-! ### Finite coproducts of paper pieces -/

variable {B : Scheme.{0}}

theorem IsPrincipalPiece.finAffine [IsAffine B] {X : Scheme.{0}} {p : X ⟶ B} (h : IsPrincipalPiece B p) :
    FinAffine X := by
  obtain ⟨m, j, F, hj, -, -⟩ := h
  exact finAffine_of_isOpenImmersion j

theorem IsFinCoprod.finAffine [IsAffine B] {X : Scheme.{0}} {p : X ⟶ B}
    (h : IsFinCoprod B (IsPaperPiece B) p) : FinAffine X := by
  induction h with
  | piece h => exact h.isPrincipalPiece.finAffine
  | sigma p _ ih => exact finAffine_sigma _ ih
  | coprod _ _ ih ih' => exact finAffine_coprod ih ih'
  | iso e _ ih => exact ih.of_iso e

theorem locallyOfFiniteType_coprodDesc {X Y : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] : LocallyOfFiniteType (coprod.desc p q) := by
  have e : (coprodIsoSigma X Y).inv ≫ coprod.desc p q =
      Sigma.desc (fun j => Sigma.ι _ j ≫ (coprodIsoSigma X Y).inv ≫ coprod.desc p q) := by
    ext; simp
  have : LocallyOfFiniteType ((coprodIsoSigma X Y).inv ≫ coprod.desc p q) := by
    rw [e]
    refine IsZariskiLocalAtSource.sigmaDesc fun j => ?_
    rcases j with ⟨⟨⟩⟩
    · rw [← Category.assoc, ι_left_coprodIsoSigma_inv, coprod.inl_desc]; infer_instance
    · rw [← Category.assoc, ι_right_coprodIsoSigma_inv, coprod.inr_desc]; infer_instance
  rw [← Iso.hom_inv_id_assoc (coprodIsoSigma X Y) (coprod.desc p q)]
  infer_instance

theorem IsFinCoprod.locallyOfFiniteType {X : Scheme.{0}} {p : X ⟶ B}
    (h : IsFinCoprod B (IsPaperPiece B) p) : LocallyOfFiniteType p := by
  induction h with
  | piece h => exact h.structure.2.2.1
  | sigma p _ ih => exact IsZariskiLocalAtSource.sigmaDesc ih
  | coprod _ _ ih ih' => exact locallyOfFiniteType_coprodDesc _ _
  | iso e _ ih => infer_instance

end StableAdams.AlgebraicPermutativeCategories
