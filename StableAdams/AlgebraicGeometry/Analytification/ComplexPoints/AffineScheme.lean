module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of affine complex schemes
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The structure map `Spec A ⟶ Spec ℂ`. -/
noncomputable abbrev specStr : Spec (.of A) ⟶ SpecC := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

/-- The affine scheme-point equivalence `Hom_{ℂ-alg}(A, ℂ) ≃ P(Spec A)`. -/
noncomputable def affPtEquiv : AffPt A ≃ Pt (specStr A) where
  toFun x := ⟨Spec.map (CommRingCat.ofHom (x : A →+* ℂ)), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, x.comp_algebraMap]; exact Spec.map_id _⟩
  invFun p := AlgHom.mk (Spec.preimage p.1).hom (fun c => by
    have h := p.2
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective p.1
    have : CommRingCat.ofHom (algebraMap ℂ A) ≫ ψ = 𝟙 _ := by
      apply Spec.map_injective; rw [Spec.map_comp, hψ, h, Spec.map_id]
    rw [← hψ, Spec.preimage_map]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom this) c)
  left_inv x := by ext a; simp
  right_inv p := Subtype.ext (by simp)

/-- Composition of over-`ℂ` scheme maps corresponds to pullback of algebra points. -/
lemma affPtEquiv_comap {B : Type} [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : AffPt B) :
    affPtEquiv A (AffPt.comap φ x) =
      Pt.map (specStr B) (Spec.map (CommRingCat.ofHom (φ : A →+* B))) (by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap]) (affPtEquiv B x) := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom ((x : B →+* ℂ).comp (φ : A →+* B))) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (A : Type) [CommRing A] [Algebra ℂ A]

lemma coef_top_comp_ΓSpecIso :
    coef (specStr A) ⊤ ≫ (Scheme.ΓSpecIso (.of A)).hom = CommRingCat.ofHom (algebraMap ℂ A) := by
  rw [coef, Category.assoc]
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ A))
  rw [show (specStr A).appLE ⊤ ⊤ le_top = (specStr A).appTop from rfl, ← Category.assoc,
    ← this, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Points of `A` as chart points of the global chart of `Spec A`. -/
noncomputable def toTopChart (x : AffPt A) : ChartPt (specStr A) ⊤ :=
  ChartPt.ofRingHom _ ((x : A →+* ℂ).comp (Scheme.ΓSpecIso (.of A)).hom.hom) (by
    have := congrArg CommRingCat.Hom.hom (coef_top_comp_ΓSpecIso A)
    rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, this]
    exact x.comp_algebraMap)

lemma chart_toTopChart (x : AffPt A) :
    chart (specStr A) (isAffineOpen_top _) (toTopChart A x) = affPtEquiv A x := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom ((x : A →+* ℂ).comp (Scheme.ΓSpecIso (.of A)).hom.hom)) ≫
    (isAffineOpen_top (Spec (.of A))).fromSpec = Spec.map (CommRingCat.ofHom (x : A →+* ℂ))
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1
  ext a
  simp

/-- The inverse of `toTopChart`. -/
noncomputable def fromTopChart (φ : ChartPt (specStr A) ⊤) : AffPt A :=
  AlgHom.mk ((ChartPt.toRingHom _ φ).comp (Scheme.ΓSpecIso (.of A)).inv.hom) (fun c => by
    have h1 := congrArg CommRingCat.Hom.hom (coef_top_comp_ΓSpecIso A)
    have h2 := congrArg CommRingCat.Hom.hom (comp_coef _ φ)
    have : (Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap ℂ A c) = (coef (specStr A) ⊤).hom c := by
      have e := RingHom.congr_fun h1 c
      calc (Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap ℂ A c)
          = (Scheme.ΓSpecIso (.of A)).inv.hom
              ((coef (specStr A) ⊤ ≫ (Scheme.ΓSpecIso (.of A)).hom).hom c) := by rw [e]; rfl
        _ = (coef (specStr A) ⊤).hom c := by simp
    change ChartPt.toRingHom _ φ ((Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap ℂ A c)) = c
    rw [this]
    exact RingHom.congr_fun h2 c)

/-- The global chart identification is a homeomorphism. -/
noncomputable def topChartHomeomorph : AffPt A ≃ₜ ChartPt (specStr A) ⊤ where
  toFun := toTopChart A
  invFun := fromTopChart A
  left_inv x := by ext a; simp [toTopChart, fromTopChart, ChartPt.ofRingHom]
  right_inv φ := by
    apply @AlgHom.coe_ringHom_injective ℂ _ ℂ _ _ _ (secAlg _ _) _ _ _
    ext a; simp [toTopChart, fromTopChart, ChartPt.ofRingHom]
  continuous_toFun := by
    rw [@AffPt.continuous_iff _ _ (secAlg _ _)]
    intro a; exact AffPt.continuous_apply _
  continuous_invFun := by
    rw [AffPt.continuous_iff]
    intro a; exact continuous_toRingHom_apply _ _

/-- The global chart of `Spec A` is a homeomorphism onto `P(Spec A)`. -/
noncomputable def chartTopHomeomorph : ChartPt (specStr A) ⊤ ≃ₜ Pt (specStr A) :=
  (isOpenEmbedding_chart (specStr A) (isAffineOpen_top _)).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (Set.range_eq_univ.mpr fun p =>
      (mem_range_chart _ (isAffineOpen_top _) p).mpr (by simp))).trans (Homeomorph.Set.univ _))

/-- `Hom_{ℂ-alg}(A,ℂ) ≃ₜ P(Spec A)`,
whose underlying map is the affine scheme-point equivalence. -/
noncomputable def affPtHomeomorph : AffPt A ≃ₜ Pt (specStr A) :=
  (topChartHomeomorph A).trans (chartTopHomeomorph A)

lemma affPtHomeomorph_apply (x : AffPt A) : affPtHomeomorph A x = affPtEquiv A x :=
  chart_toTopChart A x

end StableAdams.AlgebraicPermutativeCategories
