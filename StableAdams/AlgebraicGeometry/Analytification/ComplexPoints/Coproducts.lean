module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.OpenSubscheme
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of coproducts and of the terminal complex scheme
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories

/-- Scheme isomorphisms over `ℂ` give homeomorphisms of point spaces. -/
noncomputable def Pt.homeomorphOfIso {X Y : Scheme.{0}} {s : X ⟶ SpecC} {t : Y ⟶ SpecC}
    (e : X ≅ Y) (h : e.hom ≫ t = s) : Pt s ≃ₜ Pt t where
  toFun := Pt.map s e.hom h
  invFun := Pt.map t e.inv (by rw [← h, Iso.inv_hom_id_assoc])
  left_inv x := Subtype.ext (by simp [Pt.map])
  right_inv x := Subtype.ext (by simp [Pt.map])
  continuous_toFun := continuous_Pt_map _ _ _ _
  continuous_invFun := continuous_Pt_map _ _ _ _

/-- Open immersions over `ℂ` give open embeddings of point spaces. -/
theorem isOpenEmbedding_Pt_map_of_isOpenImmersion {X Y : Scheme.{0}} (s : X ⟶ SpecC)
    (t : Y ⟶ SpecC) (j : Y ⟶ X) [IsOpenImmersion j] (h : j ≫ s = t) :
    IsOpenEmbedding (Pt.map t j h) ∧ Set.range (Pt.map t j h) = {x | x.1 default ∈ Set.range j} := by
  have he : (j.isoOpensRange).hom ≫ (j.opensRange.ι ≫ s) = t := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, h]
  have hfac : Pt.map t j h = Pt.incl s j.opensRange ∘ Pt.homeomorphOfIso j.isoOpensRange he := by
    funext y
    apply Subtype.ext
    change y.1 ≫ j = (y.1 ≫ (j.isoOpensRange).hom) ≫ j.opensRange.ι
    rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
  rw [hfac]
  obtain ⟨hemb, hrange⟩ := isOpenEmbedding_incl s j.opensRange
  refine ⟨hemb.comp (Pt.homeomorphOfIso _ he).isOpenEmbedding, ?_⟩
  rw [Set.range_comp, (Pt.homeomorphOfIso _ he).range_coe, Set.image_univ, hrange]
  rfl

variable {ι : Type} (X : ι → Scheme.{0}) (s : ∀ i, X i ⟶ SpecC)

/-- The comparison `Σ_i P(X_i) ⟶ P(∐ X_i)`. -/
noncomputable def sigmaPt (p : Σ i, Pt (s i)) : Pt (Sigma.desc s) :=
  Pt.map (s p.1) (Sigma.ι X p.1) (Sigma.ι_desc _ _) p.2

lemma sigmaPt_injective : Function.Injective (sigmaPt X s) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hpt := congrArg (fun z : Pt (Sigma.desc s) => z.1 default) h
  change (Sigma.ι X i) (x.1 default) = (Sigma.ι X j) (y.1 default) at hpt
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp ((sigmaι_eq_iff X i j _ _).mp hpt)
  have : x.1 ≫ Sigma.ι X i = y.1 ≫ Sigma.ι X i := congrArg Subtype.val h
  rw [Subtype.ext ((cancel_mono _).mp this)]

lemma sigmaPt_surjective : Function.Surjective (sigmaPt X s) := by
  intro x
  obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk X).surjective (x.1 default)
  have hx : x.1 default ∈ Set.range (Sigma.ι X i) := ⟨z, by rw [← hz, sigmaMk_mk]⟩
  have hr := (isOpenEmbedding_Pt_map_of_isOpenImmersion (Sigma.desc s) (s i)
    (Sigma.ι X i) (Sigma.ι_desc _ _)).2
  have : x ∈ Set.range (Pt.map (s i) (Sigma.ι X i) (Sigma.ι_desc _ _)) := by
    rw [hr]; exact hx
  obtain ⟨y, hy⟩ := this
  exact ⟨⟨i, y⟩, hy⟩

/-- `Σ_i P(X_i) ≃ₜ P(∐ X_i)` via the coproduct inclusions (in particular for every finite and the
empty family). -/
noncomputable def sigmaPtHomeomorph : (Σ i, Pt (s i)) ≃ₜ Pt (Sigma.desc s) :=
  (Equiv.ofBijective _ ⟨sigmaPt_injective X s, sigmaPt_surjective X s⟩).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => continuous_Pt_map (s i) (Sigma.desc s) (Sigma.ι X i) (Sigma.ι_desc _ _))
    (isOpenMap_sigma.mpr fun i => (isOpenEmbedding_Pt_map_of_isOpenImmersion (Sigma.desc s) (s i)
      (Sigma.ι X i) (Sigma.ι_desc _ _)).1.isOpenMap)

/-- The terminal complex scheme has exactly one point. -/
noncomputable instance : Unique (Pt (𝟙 SpecC)) where
  default := ⟨𝟙 _, Category.id_comp _⟩
  uniq x := Subtype.ext (by simpa using x.2)

end StableAdams.AlgebraicPermutativeCategories
