module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.Henselian.EtaleSection
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Refinement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale surjections onto a strictly henselian local scheme have sections

Let `R` be a henselian local ring with separably closed residue field `k`. Every étale surjection
`p : U ⟶ Spec R` has a section (`exists_section_of_strictlyHenselian`):

* `p` has a `k`-point `t` over the closed point (étale fibres over `Spec k` have rational points);
* on an affine open `V = Spec A ∋ t`, the map `R → A` is étale and `t` is an `R`-algebra map
  `A → k`;
* `Algebra.Etale.exists_algHom_of_henselian` gives an `R`-algebra map `A → R`.

Sections glue over coproducts (`exists_section_sigma`): if étale surjections onto each `T i` have
sections, so do étale surjections onto `∐ T i`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace StableAdams.EtaleHomotopyType

variable (R : Type u) [CommRing R] [HenselianLocalRing R] [IsSepClosed (ResidueField R)]

/-- **Étale surjections onto `Spec R`, `R` strictly henselian local, have sections.** -/
theorem exists_section_of_strictlyHenselian {U : Scheme.{u}} (p : U ⟶ Spec (.of R)) [Etale p]
    [Surjective p] : ∃ r : Spec (.of R) ⟶ U, r ≫ p = 𝟙 _ := by
  let x₀ : Spec (.of (ResidueField R)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (residue R))
  obtain ⟨y, hy⟩ := p.surjective (x₀ (Classical.arbitrary _))
  obtain ⟨t, ht⟩ := exists_lift_of_etale (Ω := ResidueField R) p x₀ y hy
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hmem, -⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (t (Classical.arbitrary _))) isOpen_univ
  let V : U.Opens := V₀
  have hV : IsAffineOpen V := hV₀
  have hrange : Set.range t ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (Classical.arbitrary _)]
  let t' := IsOpenImmersion.lift V.ι t hrange
  have ht' : t' ≫ V.ι = t := IsOpenImmersion.lift_fac _ _ _
  let e := hV.isoSpec
  let α : CommRingCat.of R ⟶ Γ(U, V) := Spec.preimage (e.inv ≫ V.ι ≫ p)
  let ψ : Γ(U, V) ⟶ CommRingCat.of (ResidueField R) := Spec.preimage (t' ≫ e.hom)
  have hα : Spec.map α = e.inv ≫ V.ι ≫ p := Spec.map_preimage _
  have hψ : Spec.map ψ = t' ≫ e.hom := Spec.map_preimage _
  have hcomp : α ≫ ψ = CommRingCat.ofHom (residue R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hα, hψ, Category.assoc, e.hom_inv_id_assoc, ← Category.assoc, ht', ht]
  have hαe : Etale (Spec.map α) := by rw [hα]; infer_instance
  have hαr : α.hom.Etale := HasRingHomProperty.Spec_iff.mp hαe
  letI : Algebra R Γ(U, V) := α.hom.toAlgebra
  haveI : Algebra.Etale R Γ(U, V) := hαr
  let φ : Γ(U, V) →ₐ[R] ResidueField R :=
    { ψ.hom with
      commutes' := fun r => congrArg (fun g => g.hom r) hcomp }
  obtain ⟨σ⟩ := Algebra.Etale.exists_algHom_of_henselian φ
  have hσ : α ≫ CommRingCat.ofHom σ.toRingHom = 𝟙 _ := by
    ext r
    exact σ.commutes r
  refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ e.inv ≫ V.ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← hα, ← Spec.map_comp, hσ, Spec.map_id]

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-! ### Coproducts -/

/-- **Sections glue over coproducts**: if étale surjections onto each `T i` have sections, so do
étale surjections onto `∐ T i`. -/
theorem exists_section_sigma {ι : Type u} (T : ι → Scheme.{u})
    (hT : ∀ i {U : Scheme.{u}} (p : U ⟶ T i) [Etale p] [Surjective p], ∃ r : T i ⟶ U, r ≫ p = 𝟙 _)
    {U : Scheme.{u}} (p : U ⟶ ∐ T) [Etale p] [Surjective p] : ∃ r : ∐ T ⟶ U, r ≫ p = 𝟙 _ := by
  choose s hs using fun i => hT i (pullback.fst (Sigma.ι T i) p)
  refine ⟨Sigma.desc fun i => s i ≫ pullback.snd (Sigma.ι T i) p, ?_⟩
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_desc_assoc, Category.assoc, ← pullback.condition, reassoc_of% hs i,
    Category.comp_id]

end StableAdams.EtaleHomotopyType
