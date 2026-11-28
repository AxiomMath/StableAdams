module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite projections are analytic coverings off the discriminant

* `isLocHomeo_comap_etale`: an étale map of complex algebras induces a local homeomorphism of complex
  points (the scheme statement `isLocalHomeomorph_Pt_map_of_etale`, transported through `affPtHomeomorph`);
* `isOpenEmbedding_coordMap_id`: the coordinate map `AffPt ℂ[x₁, …, x_d] → ℂᵈ` is an open embedding;
* **`isCoveringMapOn_coordMap`**: if `g : ℂ[x] → S` is finite and `S_{g h}` is étale over `ℂ[x]`, then the analytic
  projection `AffPt S → ℂᵈ` is a covering map over `{z | h(z) ≠ 0}` (a closed map with finite fibres that is a local
  homeomorphism there, Mathlib's `IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **Étale maps give local homeomorphisms of complex points.** -/
theorem isLocHomeo_comap_etale {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (h : (φ : A →+* B).Etale) : IsLocalHomeomorph (AffPt.comap φ) := by
  let f : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (φ : A →+* B))
  have hf : f ≫ specStr A = specStr B := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap]
  haveI : Etale f := (HasRingHomProperty.Spec_iff (P := @Etale)).2 h
  have hloc := isLocalHomeomorph_Pt_map_of_etale (specStr B) (specStr A) f hf
  have heq : AffPt.comap φ = (affPtHomeomorph A).symm ∘ Pt.map (specStr B) f hf ∘ affPtHomeomorph B := by
    funext x
    apply (affPtHomeomorph A).injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, affPtHomeomorph_apply]
    exact affPtEquiv_comap A φ x
  rw [heq]
  exact (affPtHomeomorph A).symm.isLocalHomeomorph.comp (hloc.comp (affPtHomeomorph B).isLocalHomeomorph)

lemma isOpenEmbedding_coordMap_id (d : ℕ) :
    IsOpenEmbedding (coordMap (AlgHom.id ℂ (MvPolynomial (Fin d) ℂ))) := by
  obtain ⟨hce, hrange, -⟩ := finite_type_affine_point_closed_locus (AlgHom.id ℂ (MvPolynomial (Fin d) ℂ))
    Function.surjective_id
  have huniv : zeroLocus (AlgHom.id ℂ (MvPolynomial (Fin d) ℂ)) = Set.univ := by
    ext z
    simp only [zeroLocus, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro p hp
    rw [RingHom.mem_ker] at hp
    change p = 0 at hp
    rw [hp, map_zero]
  exact { toIsEmbedding := hce.isEmbedding, isOpen_range := by rw [hrange, huniv]; exact isOpen_univ }

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ} {g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] S}

/-- **The analytic projection is a covering map off the hypersurface `h = 0`.** -/
theorem isCoveringMapOn_coordMap (hg : (g : MvPolynomial (Fin d) ℂ →+* S).Finite)
    (h : MvPolynomial (Fin d) ℂ)
    (het : ((algebraMap S (Localization.Away (g h))).comp (g : MvPolynomial (Fin d) ℂ →+* S)).Etale) :
    IsCoveringMapOn (coordMap g) {z | MvPolynomial.eval z h ≠ 0} := by
  haveI : T2Space (AffPt S) := AffPt.isEmbedding_eval.t2Space
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Localization.Away (g h) :=
    (IsScalarTower.toAlgHom ℂ S (Localization.Away (g h))).comp g
  have hψ : IsLocalHomeomorph (AffPt.comap ψ) := isLocHomeo_comap_etale ψ het
  have hfac : coordMap g ∘ restrictAway (g h) =
      coordMap (AlgHom.id ℂ (MvPolynomial (Fin d) ℂ)) ∘ AffPt.comap ψ := by
    funext y; funext i; rfl
  have hcomp : IsLocalHomeomorph (coordMap g ∘ restrictAway (g h)) := by
    rw [hfac]; exact (isOpenEmbedding_coordMap_id d).isLocalHomeomorph.comp hψ
  have hloc : IsLocalHomeomorphOn (coordMap g) (restrictAway (g h) '' Set.univ) :=
    IsLocalHomeomorphOn.of_comp_right hcomp.isLocalHomeomorphOn
      (isOpenEmbedding_restrictAway (g h)).1.isLocalHomeomorph.isLocalHomeomorphOn
  have hpre : coordMap g ⁻¹' {z | MvPolynomial.eval z h ≠ 0} = restrictAway (g h) '' Set.univ := by
    rw [Set.image_univ, range_restrictAway]
    ext χ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [apply_q_eq_eval]
  refine (isProperMap_coordMap hg).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun z _ => finite_fibre_coordMap hg z) ?_
  rw [hpre]; exact hloc

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
