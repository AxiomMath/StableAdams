module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
import StableAdams.AlgebraicGeometry.Morphisms.EtaleSectionHenselian
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale-acyclic schemes

A scheme `T` is *étale acyclic* (Artin; Hübner–Schmidt, *The tame site of a scheme*, Def. 7.8)
if every étale surjection onto `T` has a section.

* `IsEtaleAcyclic.lift`: maps from an acyclic scheme lift along étale surjections.
* `IsEtaleAcyclic.exists_affine_factor`: for `T` quasi-compact and acyclic, any map `T ⟶ V`
  factors through a finite coproduct of affine opens of `V`, which is affine and étale over `V`.
* `isEtaleAcyclic_strictlyHenselian`: the spectrum of a henselian local ring with separably closed
  residue field is étale acyclic.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

/-- **Étale-acyclic schemes**: every étale surjection onto `T` has a section. -/
def IsEtaleAcyclic (T : Scheme.{u}) : Prop :=
  ∀ ⦃U : Scheme.{u}⦄ (p : U ⟶ T) [Etale p] [Surjective p], ∃ r : T ⟶ U, r ≫ p = 𝟙 T

namespace IsEtaleAcyclic

variable {T : Scheme.{u}}

/-- Maps from an acyclic scheme lift along étale surjections. -/
theorem lift (hT : IsEtaleAcyclic T) {Y V : Scheme.{u}} (g : T ⟶ Y) (q : V ⟶ Y) [Etale q]
    [Surjective q] : ∃ g' : T ⟶ V, g' ≫ q = g := by
  obtain ⟨r, hr⟩ := hT (pullback.fst g q)
  exact ⟨r ≫ pullback.snd g q, by rw [Category.assoc, ← pullback.condition, reassoc_of% hr]⟩

/-- Acyclicity is invariant under isomorphism. -/
theorem of_iso (hT : IsEtaleAcyclic T) {T' : Scheme.{u}} (e : T' ≅ T) : IsEtaleAcyclic T' := by
  intro U p _ _
  obtain ⟨r, hr⟩ := hT.lift e.inv p
  exact ⟨e.hom ≫ r, by rw [Category.assoc, hr, e.hom_inv_id]⟩

/-- Lifting through a map whose image is covered: if `w : W ⟶ V` is étale and its range contains
the range of `g : T ⟶ V`, then `g` factors through `w`. -/
theorem lift_of_range (hT : IsEtaleAcyclic T) {V W : Scheme.{u}} (g : T ⟶ V) (w : W ⟶ V)
    [Etale w] (hw : Set.range g ⊆ Set.range w) : ∃ g' : T ⟶ W, g' ≫ w = g := by
  have : Surjective (pullback.fst g w) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨y, hy⟩ := hw ⟨t, rfl⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback t y hy.symm
    exact ⟨z, hz⟩
  obtain ⟨r, hr⟩ := hT (pullback.fst g w)
  exact ⟨r ≫ pullback.snd g w, by rw [Category.assoc, ← pullback.condition, reassoc_of% hr]⟩

/-- **Affine replacement.** A map from a quasi-compact acyclic scheme factors through a finite
coproduct of affine opens of the target; that coproduct is affine and étale over the target. -/
theorem exists_affine_factor (hT : IsEtaleAcyclic T) [CompactSpace T] {V : Scheme.{u}}
    (g : T ⟶ V) :
    ∃ (W : Scheme.{u}) (_ : IsAffine W) (w : W ⟶ V) (_ : Etale w) (g' : T ⟶ W), g' ≫ w = g := by
  have hc : IsCompact (Set.range g) := isCompact_range g.continuous
  have hcov : Set.range g ⊆ ⋃ (U : V.affineOpens), (U : Set V) := fun v _ => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hvU, -⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ v) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hvU⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun U : V.affineOpens => (U : Set V))
    (fun U => (U : V.Opens).isOpen) hcov
  let Y : s → Scheme.{u} := fun U => (U.1 : V.Opens).toScheme
  have : ∀ U : s, IsAffine (Y U) := fun U => U.1.2
  let w : ∐ Y ⟶ V := Sigma.desc fun U => (U.1 : V.Opens).ι
  have hw : Etale w :=
    @IsZariskiLocalAtSource.sigmaDesc _ (HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
      (Q := RingHom.Etale)) _ _ _ _ _ fun _ => inferInstance
  have hrange : Set.range g ⊆ Set.range w := by
    intro v hv
    obtain ⟨U, hU, hvU⟩ := Set.mem_iUnion₂.mp (hs hv)
    have hv' : v ∈ Set.range (U : V.Opens).ι := by rw [Scheme.Opens.range_ι]; exact hvU
    obtain ⟨z, rfl⟩ := hv'
    exact ⟨Sigma.ι Y ⟨U, hU⟩ z, by
      rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩
  obtain ⟨g', hg'⟩ := hT.lift_of_range g w hrange
  exact ⟨∐ Y, inferInstance, w, hw, g', hg'⟩

end IsEtaleAcyclic

theorem isEtaleAcyclic_strictlyHenselian (R : Type u) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] : IsEtaleAcyclic (Spec (.of R)) :=
  fun _ p _ _ => exists_section_of_strictlyHenselian R p

end StableAdams.EtaleHomotopyType
