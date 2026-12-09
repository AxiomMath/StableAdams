module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Refining étale surjections onto affine schemes by standard étale algebras

For an étale surjection `p : W ⟶ Spec R` there are finitely many standard étale `R`-algebras
`(P k).Ring` with maps `ψ k : Spec (P k).Ring ⟶ W` over `Spec R`, whose images jointly cover
`Spec R` (`exists_standard_refinement`). Each point of `W` has an affine neighbourhood
`Spec C` with `C` étale over `R`. Stacks 00UE gives a standard étale basic open `D(f)` of `C` around the
point, the images in `Spec R` are open, and `Spec R` is quasi-compact.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable {R : CommRingCat.{u}}

/-- One standard étale chart through a given point of `W`. -/
theorem exists_standard_chart {W : Scheme.{u}} (pW : W ⟶ Spec R) [Etale pW] (w : W) :
    ∃ (P : StandardEtalePair R) (ψ : Spec (.of P.Ring) ⟶ W),
      ψ ≫ pW = Spec.map (CommRingCat.ofHom (algebraMap R P.Ring)) ∧
        pW w ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R P.Ring))) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ w) isOpen_univ
  let V' : W.Opens := V
  have hV' : IsAffineOpen V' := hV
  let e := hV'.isoSpec
  let α : R ⟶ Γ(W, V') := Spec.preimage (e.inv ≫ V'.ι ≫ pW)
  have hα : Spec.map α = e.inv ≫ V'.ι ≫ pW := Spec.map_preimage _
  have hαe : Etale (Spec.map α) := by rw [hα]; infer_instance
  letI : Algebra R Γ(W, V') := α.hom.toAlgebra
  haveI : Algebra.Etale R Γ(W, V') := HasRingHomProperty.Spec_iff.mp hαe
  let x : V'.toScheme := ⟨w, hwV⟩
  let q : Spec Γ(W, V') := e.hom x
  have hq : Spec.map α q = pW w := by
    rw [hα]
    change pW (V'.ι ((e.hom ≫ e.inv) x)) = pW w
    rw [e.hom_inv_id]
    rfl
  haveI := q.isPrime
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q.asIdeal
  obtain ⟨Pr⟩ := hst.nonempty_standardEtalePresentation
  let β : Γ(W, V') ⟶ CommRingCat.of Pr.P.Ring :=
    CommRingCat.ofHom (Pr.equivRing.toAlgHom.toRingHom.comp
      (algebraMap Γ(W, V') (Localization.Away f)))
  have hβ : α ≫ β = CommRingCat.ofHom (algebraMap R Pr.P.Ring) := by
    ext r
    change Pr.equivRing (algebraMap Γ(W, V') (Localization.Away f) (algebraMap R Γ(W, V') r)) =
      algebraMap R Pr.P.Ring r
    rw [← IsScalarTower.algebraMap_apply R Γ(W, V') (Localization.Away f), AlgEquiv.commutes]
  refine ⟨Pr.P, Spec.map β ≫ e.inv ≫ V'.ι, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hα, ← Spec.map_comp, hβ]
  · have hmem := (Set.ext_iff.mp
      (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f) q).mpr hfQ
    obtain ⟨y, hy⟩ := hmem
    have hring : CommRingCat.ofHom (algebraMap R Pr.P.Ring) ≫
        CommRingCat.ofHom Pr.equivRing.symm.toAlgHom.toRingHom =
          α ≫ CommRingCat.ofHom (algebraMap Γ(W, V') (Localization.Away f)) := by
      ext r
      change Pr.equivRing.symm (algebraMap R Pr.P.Ring r) =
        algebraMap Γ(W, V') (Localization.Away f) (algebraMap R Γ(W, V') r)
      rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    refine ⟨PrimeSpectrum.comap Pr.equivRing.symm.toAlgHom.toRingHom y, ?_⟩
    rw [← hq]
    change PrimeSpectrum.comap (algebraMap R Pr.P.Ring)
      (PrimeSpectrum.comap Pr.equivRing.symm.toAlgHom.toRingHom y) = PrimeSpectrum.comap α.hom q
    rw [← PrimeSpectrum.comap_comp_apply, ← hy, ← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun φ => PrimeSpectrum.comap φ y)
      (congrArg CommRingCat.Hom.hom hring)

/-- **Standard étale refinement** of an étale surjection onto an affine scheme. -/
theorem exists_standard_refinement {W : Scheme.{u}} (pW : W ⟶ Spec R) [Etale pW]
    [Surjective pW] :
    ∃ (m : ℕ) (P : Fin m → StandardEtalePair R) (ψ : ∀ k, Spec (.of (P k).Ring) ⟶ W),
      (∀ k, ψ k ≫ pW = Spec.map (CommRingCat.ofHom (algebraMap R (P k).Ring))) ∧
        ∀ z : Spec R, ∃ k, z ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (P k).Ring))) := by
  choose w hw using fun z : Spec R => pW.surjective z
  choose P ψ hψ hz using fun z : Spec R => exists_standard_chart pW (w z)
  have hopen : ∀ z, IsOpen (Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (P z).Ring)))) :=
    fun z => by
      have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R (P z).Ring))) :=
        HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
      exact (Spec.map _).isOpenMap.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen fun z _ =>
    Set.mem_iUnion.mpr ⟨z, by have := hz z; rw [hw z] at this; exact this⟩
  let e := s.equivFin
  refine ⟨s.card, fun k => P (e.symm k).1, fun k => ψ (e.symm k).1, fun k => hψ _, fun z => ?_⟩
  obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  refine ⟨e ⟨t, ht⟩, ?_⟩
  show z ∈ Set.range (Spec.map (CommRingCat.ofHom
    (algebraMap R (P (e.symm (e ⟨t, ht⟩)).1).Ring)))
  rw [Equiv.symm_apply_apply]; exact hzt

end StableAdams.EtaleHomotopyType
