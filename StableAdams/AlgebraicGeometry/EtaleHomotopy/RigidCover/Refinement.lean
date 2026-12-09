module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Morphisms.Etale.OverField
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid covers refine étale coverings

Let `X` be a locally Noetherian scheme and `Ω` a separably closed field. Every jointly
surjective family of étale maps `{U_i ⟶ X}` is refined by a rigid separated cover: for each
geometric point `x : Spec Ω ⟶ X` there is an index `i` and an `X`-map from the neighbourhood
`U_x` to `U_i`. Thus rigid separated covers are cofinal among étale coverings of `X`.

Ingredients: a nonempty scheme étale over `Spec Ω` has a section (finite separable extensions
of a separably closed field are trivial); hence each geometric point lifts through some `U_i`;
an affine open around the lift is separated over `X`; its marked connected component is the
neighbourhood.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A nonempty scheme étale over a separably closed field has a rational point. -/
theorem exists_section_of_etale (P : Scheme.{u}) [Nonempty P] (g : P ⟶ Spec (.of Ω)) [Etale g] :
    ∃ s : Spec (.of Ω) ⟶ P, s ≫ g = 𝟙 _ := by
  obtain ⟨I, K, _, _, hK, e, he⟩ := (etale_iff_decomposition Ω P g).mp ‹_›
  obtain ⟨p⟩ := ‹Nonempty P›
  let j : I := ((sigmaMk fun i => Spec (.of (K i))).symm (e.hom p)).1
  have := (hK j).2
  have hb : Function.Bijective (algebraMap Ω (K j)) := IsSepClosed.algebraMap_bijective Ω (K j)
  have : IsIso (CommRingCat.ofHom (algebraMap Ω (K j))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  refine ⟨inv (Spec.map (CommRingCat.ofHom (algebraMap Ω (K j)))) ≫
    Sigma.ι (fun i => Spec (.of (K i))) j ≫ e.inv, ?_⟩
  rw [← he, Category.assoc, Category.assoc, e.inv_hom_id_assoc, Sigma.ι_desc, IsIso.inv_hom_id]

/-- A geometric point in the image of an étale map lifts through it. -/
theorem exists_lift_of_etale {X U : Scheme.{u}} (f : U ⟶ X) [Etale f]
    (x : Spec (.of Ω) ⟶ X) (y : U) (hy : f y = x (Classical.arbitrary _)) :
    ∃ t : Spec (.of Ω) ⟶ U, t ≫ f = x := by
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := f)
    (Classical.arbitrary _) y hy.symm
  have : Nonempty ↥(pullback x f) := ⟨z⟩
  obtain ⟨s, hs⟩ := exists_section_of_etale (pullback x f) (pullback.fst x f)
  refine ⟨s ≫ pullback.snd x f, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-- **Rigid covers refine étale coverings.** For a locally Noetherian scheme `X` and a separably
closed field `Ω`, every jointly surjective family of étale maps `{U_i ⟶ X}` is refined by a
rigid separated cover `A`: each neighbourhood `U_x` admits an `X`-map to some `U_i`. -/
theorem RigidCover.exists_refinement {X : Scheme.{u}} [IsLocallyNoetherian X] {ι : Type*}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    (hf : ∀ z : X, ∃ i, z ∈ Set.range (f i)) :
    ∃ (A : RigidCover Ω X) (σ : (Spec (.of Ω) ⟶ X) → ι)
      (a : ∀ x, (A.nbhd x).U ⟶ U (σ x)), ∀ x, a x ≫ f (σ x) = (A.nbhd x).p := by
  have key : ∀ x : Spec (.of Ω) ⟶ X, ∃ (i : ι) (N : SepEtaleNbhd Ω x) (a : N.U ⟶ U i),
      a ≫ f i = N.p := by
    intro x
    obtain ⟨i, y, hy⟩ := hf (x (Classical.arbitrary _))
    obtain ⟨t, ht⟩ := exists_lift_of_etale (f i) x y hy
    obtain ⟨V, hV, htV, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := t (Classical.arbitrary _)) (U := ⊤) trivial
    have hrange : Set.range t ⊆ Set.range V.ι := by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι, Subsingleton.elim s (Classical.arbitrary _)]
      exact htV
    let t' := IsOpenImmersion.lift V.ι t hrange
    have ht' : t' ≫ V.ι = t := IsOpenImmersion.lift_fac _ _ _
    have : IsAffine V := hV
    have : IsSeparated (V.ι ≫ f i) := inferInstance
    have hx : t' ≫ (V.ι ≫ f i) = x := by rw [← Category.assoc, ht', ht]
    exact ⟨i, RigidCover.compNbhd (V.ι ≫ f i) t' x hx,
      RigidCover.compNbhdι _ _ _ _ ≫ V.ι, by
        rw [Category.assoc, ← RigidCover.compNbhdι_p]⟩
  choose σ N a ha using key
  exact ⟨⟨N⟩, σ, a, ha⟩

end StableAdams.EtaleHomotopyType
