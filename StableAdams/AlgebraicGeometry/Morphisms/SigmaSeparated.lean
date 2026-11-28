module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Coproducts of separated morphisms are separated

For a family `fᵢ : Aᵢ ⟶ Y` of separated morphisms of schemes, `Sigma.desc f : ∐ Aᵢ ⟶ Y` is
separated: the diagonal is an immersion, and its range is closed because the open pieces
`Aᵢ ×_Y Aⱼ` of `∐A ×_Y ∐A` meet it in the empty set (`i ≠ j`) or in the closed range of the
diagonal of `fᵢ` (`i = j`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable {σ : Type u} {A : σ → Scheme.{u}} {Y : Scheme.{u}} (f : ∀ i, A i ⟶ Y)

/-- The open piece `Aᵢ ×_Y Aⱼ ⟶ ∐A ×_Y ∐A`. -/
abbrev sigmaPair (i j : σ) :
    pullback (f i) (f j) ⟶ pullback (Sigma.desc f) (Sigma.desc f) :=
  pullback.map _ _ _ _ (Sigma.ι A i) (Sigma.ι A j) (𝟙 Y) (by simp) (by simp)

@[reassoc]
lemma diagonal_sigmaPair (i : σ) :
    pullback.diagonal (f i) ≫ sigmaPair f i i = Sigma.ι A i ≫ pullback.diagonal (Sigma.desc f) := by
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, pullback.diagonal_fst_assoc, Category.assoc,
      pullback.diagonal_fst, Category.comp_id]
  · erw [Category.assoc, pullback.lift_snd, pullback.diagonal_snd_assoc, Category.assoc,
      pullback.diagonal_snd, Category.comp_id]

lemma sigmaPair_fst_apply (i j : σ) (q) :
    pullback.fst (Sigma.desc f) (Sigma.desc f) (sigmaPair f i j q) =
      Sigma.ι A i (pullback.fst (f i) (f j) q) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst]

lemma sigmaPair_snd_apply (i j : σ) (q) :
    pullback.snd (Sigma.desc f) (Sigma.desc f) (sigmaPair f i j q) =
      Sigma.ι A j (pullback.snd (f i) (f j) q) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_snd]

lemma diagonal_fst_apply {T S : Scheme.{u}} (g : T ⟶ S) (x : T) :
    pullback.fst g g (pullback.diagonal g x) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl

lemma diagonal_snd_apply {T S : Scheme.{u}} (g : T ⟶ S) (x : T) :
    pullback.snd g g (pullback.diagonal g x) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; rfl

/-- **A coproduct of separated morphisms is separated.** -/
theorem isSeparated_sigmaDesc [∀ i, IsSeparated (f i)] : IsSeparated (Sigma.desc f) := by
  constructor
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨⟨i, a⟩, ha⟩ := (sigmaMk A).surjective (pullback.fst (Sigma.desc f) (Sigma.desc f) z)
  obtain ⟨⟨j, b⟩, hb⟩ := (sigmaMk A).surjective (pullback.snd (Sigma.desc f) (Sigma.desc f) z)
  rw [sigmaMk_mk] at ha hb
  have hz' : z ∈ Set.range (sigmaPair f i j) := by
    rw [Scheme.Pullback.range_map]
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  obtain ⟨p, rfl⟩ := hz'
  let S := (sigmaPair f i j) ⁻¹' Set.range (pullback.diagonal (Sigma.desc f))
  have hS : IsClosed S := by
    by_cases hij : i = j
    · subst hij
      have hSe : S = Set.range (pullback.diagonal (f i)) := by
        ext q
        constructor
        · rintro ⟨x, hx⟩
          have h1 : x = Sigma.ι A i (pullback.fst (f i) (f i) q) := by
            have := congrArg (pullback.fst (Sigma.desc f) (Sigma.desc f)) hx
            rwa [diagonal_fst_apply, sigmaPair_fst_apply] at this
          refine ⟨pullback.fst (f i) (f i) q, (sigmaPair f i i).isOpenEmbedding.injective ?_⟩
          rw [← Scheme.Hom.comp_apply, diagonal_sigmaPair, Scheme.Hom.comp_apply, ← h1, hx]
        · rintro ⟨y, rfl⟩
          exact ⟨Sigma.ι A i y, by
            rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, diagonal_sigmaPair]⟩
      rw [hSe]
      exact (pullback.diagonal (f i)).isClosedEmbedding.isClosed_range
    · have hSe : S = ∅ := by
        ext q
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, hx⟩
        have h1 := congrArg (pullback.fst (Sigma.desc f) (Sigma.desc f)) hx
        have h2 := congrArg (pullback.snd (Sigma.desc f) (Sigma.desc f)) hx
        rw [diagonal_fst_apply, sigmaPair_fst_apply] at h1
        rw [diagonal_snd_apply, sigmaPair_snd_apply] at h2
        have := (sigmaι_eq_iff A i j _ _).1 (h1.symm.trans h2)
        exact hij (congrArg Sigma.fst this)
      rw [hSe]
      exact isClosed_empty
  refine ⟨(sigmaPair f i j) '' Sᶜ, ?_,
    (sigmaPair f i j).isOpenEmbedding.isOpenMap _ hS.isOpen_compl, ⟨p, hz, rfl⟩⟩
  rintro _ ⟨q, hq, rfl⟩ hq'
  exact hq hq'

end StableAdams.EtaleHomotopyType
