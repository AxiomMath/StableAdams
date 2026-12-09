module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Products
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closed immersions and Hausdorff analytic point spaces
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories

namespace AffPt

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Pullback along a surjective algebra map is a closed embedding onto the points killing the
kernel. -/
theorem isClosedEmbedding_comap (φ : A →ₐ[ℂ] B) (hφ : Function.Surjective φ) :
    IsClosedEmbedding (comap φ) ∧
      Set.range (comap φ) = {x : AffPt A | ∀ a ∈ RingHom.ker φ.toRingHom, x a = 0} := by
  have hinj : Function.Injective (comap φ) := by
    intro x y h
    apply AlgHom.ext; intro b
    obtain ⟨a, rfl⟩ := hφ b
    exact congrArg (fun z : AffPt A => z a) h
  have hrange : Set.range (comap φ) = {x : AffPt A | ∀ a ∈ RingHom.ker φ.toRingHom, x a = 0} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩ a ha
      change y (φ a) = 0
      rw [show φ a = 0 from ha, map_zero]
    · refine ⟨AlgHom.liftOfSurjective φ hφ x (fun a ha => hx a ha), ?_⟩
      ext a
      exact AlgHom.liftOfSurjective_apply φ hφ x (fun a ha => hx a ha) a
  choose pre hpre using hφ
  let G : AffPt A → (B → ℂ) := fun x b => x (pre b)
  have hG : Continuous G := continuous_pi fun b => continuous_apply (pre b)
  have hGc : G ∘ comap φ = eval := by
    funext y b
    simp [G, eval, hpre]
  have hind : IsInducing (comap φ) := by
    refine IsInducing.of_comp (continuous_comap φ) hG ?_
    rw [hGc]; exact isEmbedding_eval.isInducing
  have hclosed : IsClosed (Set.range (comap φ)) := by
    rw [hrange]
    have : {x : AffPt A | ∀ a ∈ RingHom.ker φ.toRingHom, x a = 0} =
        ⋂ a ∈ RingHom.ker φ.toRingHom, {x : AffPt A | x a = 0} := by
      ext; simp
    rw [this]
    exact isClosed_biInter fun a _ => isClosed_eq (continuous_apply a) continuous_const
  exact ⟨⟨⟨hind, hinj⟩, hclosed⟩, hrange⟩

end AffPt

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {Z X : Scheme.{0}} (s : X ⟶ SpecC) (i : Z ⟶ X) [IsClosedImmersion i]

lemma isClosedEmbedding_comapApp_closed {U : X.Opens} (hU : IsAffineOpen U) :
    IsClosedEmbedding (ChartPt.comapApp (i ≫ s) s i rfl (V := U) (W := i ⁻¹ᵁ U) le_rfl) := by
  letI := secAlg s U
  letI := secAlg (i ≫ s) (i ⁻¹ᵁ U)
  let Φ : Γ(X, U) →ₐ[ℂ] Γ(Z, i ⁻¹ᵁ U) :=
    { (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom with
      commutes' := fun c => by
        have := congrArg CommRingCat.Hom.hom (coef_comp_appLE (i ≫ s) s i rfl (V := U)
          (W := i ⁻¹ᵁ U) le_rfl)
        exact RingHom.congr_fun this c }
  have hΦ : Function.Surjective Φ := by
    have := i.app_surjective U hU
    rwa [Scheme.Hom.app_eq_appLE] at this
  have : ChartPt.comapApp (i ≫ s) s i rfl (V := U) (W := i ⁻¹ᵁ U) le_rfl = AffPt.comap Φ := by
    funext ξ; rfl
  rw [this]
  exact (AffPt.isClosedEmbedding_comap Φ hΦ).1

lemma isClosed_Pt_iff (C : Set (Pt s)) :
    IsClosed C ↔ ∀ U : X.affineOpens, IsClosed (chart s U.2 ⁻¹' C) := by
  rw [← isOpen_compl_iff, isOpen_Pt_iff]
  simp only [Set.preimage_compl, isOpen_compl_iff]

/-- A closed immersion of
complex schemes induces a closed embedding of point spaces (no reducedness assumed). -/
theorem isClosedEmbedding_Pt_map_of_isClosedImmersion (sZ : Z ⟶ SpecC) (h : i ≫ s = sZ) :
    IsClosedEmbedding (Pt.map sZ i h) := by
  subst h
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_Pt_map _ s i rfl)
    (fun x y hxy => Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val hxy))) fun C hC => ?_
  rw [isClosed_Pt_iff]
  rintro ⟨U, hU⟩
  have hW : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  have key : chart s hU ⁻¹' (Pt.map (i ≫ s) i rfl '' C) =
      ChartPt.comapApp (i ≫ s) s i rfl (V := U) (W := i ⁻¹ᵁ U) le_rfl '' (chart _ hW ⁻¹' C) := by
    ext φ
    constructor
    · rintro ⟨z, hzC, hz⟩
      have hzW : z.1 default ∈ i ⁻¹ᵁ U := by
        have := chart_apply_mem s hU φ
        rw [← hz] at this
        exact this
      obtain ⟨ξ, hξ⟩ := (mem_range_chart _ hW z).mpr hzW
      refine ⟨ξ, show chart _ hW ξ ∈ C by rw [hξ]; exact hzC, chart_injective s hU ?_⟩
      rw [← map_chart (i ≫ s) s i rfl hU hW le_rfl, hξ, hz]
    · rintro ⟨ξ, hξC, rfl⟩
      exact ⟨_, hξC, (map_chart (i ≫ s) s i rfl hU hW le_rfl ξ)⟩
  rw [key]
  exact (isClosedEmbedding_comapApp_closed s i hU).isClosedMap _
    (hC.preimage (continuous_chart _ hW))

/-- If `X ⟶ Spec ℂ` is
separated, then `P(X)` is Hausdorff. -/
theorem t2Space_Pt [IsSeparated s] : T2Space (Pt s) := by
  rw [t2_iff_isClosed_diagonal]
  have hΔ : pullback.diagonal s ≫ prodStr s s = s := by simp [prodStr]
  have hce := isClosedEmbedding_Pt_map_of_isClosedImmersion (prodStr s s) (pullback.diagonal s) s hΔ
  have : Set.diagonal (Pt s) = prodPtHomeomorph s s '' Set.range (Pt.map s _ hΔ) := by
    ext ⟨a, b⟩
    constructor
    · rintro (rfl : a = b)
      refine ⟨Pt.map s _ hΔ a, ⟨a, rfl⟩, ?_⟩
      ext
      · change (a.1 ≫ pullback.diagonal s) ≫ pullback.fst s s = a.1
        rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · change (a.1 ≫ pullback.diagonal s) ≫ pullback.snd s s = a.1
        rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      have h1 := congrArg (fun p => p.1.1) hx
      have h2 := congrArg (fun p => p.2.1) hx
      simp only at h1 h2
      change (x.1 ≫ pullback.diagonal s) ≫ pullback.fst s s = a.1 at h1
      change (x.1 ≫ pullback.diagonal s) ≫ pullback.snd s s = b.1 at h2
      rw [Category.assoc, pullback.diagonal_fst, Category.comp_id] at h1
      rw [Category.assoc, pullback.diagonal_snd, Category.comp_id] at h2
      exact Subtype.ext (h1.symm.trans h2)
  rw [this]
  exact (prodPtHomeomorph s s).isClosedMap _ hce.isClosed_range

end StableAdams.AlgebraicPermutativeCategories
