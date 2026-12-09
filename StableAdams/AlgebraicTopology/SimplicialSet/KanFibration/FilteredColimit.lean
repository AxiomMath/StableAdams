module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of Kan fibrations

For a small filtered category `J` and a natural transformation `p : A ⟶ B` of `J`-diagrams of
simplicial sets whose components are Kan fibrations, the induced map `colim A → colim B` is a Kan
fibration, without injectivity or fibrancy hypotheses on the transition maps: a horn-lifting square
factors through a stage (horns and simplices are finitely presentable), commutes after passing to
a later stage, and is filled there.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

variable {J : Type} [SmallCategory J] [IsFiltered J]

instance coyoneda_finite_preservesColimitsOfShape_filtered (X : SSet.{u}) [X.Finite] :
    PreservesColimitsOfShape J (coyoneda.obj (op X)) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) :=
    preservesFilteredColimitsOfSize_shrink _
  infer_instance

/-- **Filtered colimits of Kan fibrations are Kan fibrations.** -/
theorem rlp_colimMap {A B : J ⥤ SSet.{u}} (p : A ⟶ B)
    (hp : ∀ j, SSet.modelCategoryQuillen.J.rlp (p.app j)) :
    SSet.modelCategoryQuillen.J.rlp (colimMap p) := by
  intro X Y ι hι
  have hι' := hι
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hι'
  obtain ⟨n, ⟨i⟩⟩ := hι'
  refine ⟨fun {t b} sq => ?_⟩
  have hA := isColimitOfPreserves (coyoneda.obj (op (Λ[n + 1, i] : SSet.{u}))) (colimit.isColimit A)
  have hBΛ := isColimitOfPreserves (coyoneda.obj (op (Λ[n + 1, i] : SSet.{u})))
    (colimit.isColimit B)
  have hB := isColimitOfPreserves (coyoneda.obj (op (Δ[n + 1] : SSet.{u}))) (colimit.isColimit B)
  obtain ⟨k, t', ht'⟩ := Types.jointly_surjective_of_isColimit hA t
  obtain ⟨k', b', hb'⟩ := Types.jointly_surjective_of_isColimit hB b
  change t' ≫ colimit.ι A k = t at ht'
  change b' ≫ colimit.ι B k' = b at hb'
  let m := IsFiltered.max k k'
  let t₁ := t' ≫ A.map (IsFiltered.leftToMax k k')
  let b₁ := b' ≫ B.map (IsFiltered.rightToMax k k')
  have ht₁ : t₁ ≫ colimit.ι A m = t := by
    rw [Category.assoc, colimit.w, ht']
  have hb₁ : b₁ ≫ colimit.ι B m = b := by
    rw [Category.assoc, colimit.w, hb']
  have heq : (coyoneda.obj (op (Λ[n + 1, i] : SSet.{u}))).map (colimit.ι B m) (t₁ ≫ p.app m) =
      (coyoneda.obj (op (Λ[n + 1, i] : SSet.{u}))).map (colimit.ι B m)
        (Λ[n + 1, i].ι ≫ b₁) := by
    change (t₁ ≫ p.app m) ≫ colimit.ι B m = (Λ[n + 1, i].ι ≫ b₁) ≫ colimit.ι B m
    rw [Category.assoc, ← ι_colimMap, ← Category.assoc, ht₁, Category.assoc, hb₁]
    exact sq.w
  obtain ⟨m', f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hBΛ _ _).1 heq
  change (t₁ ≫ p.app m) ≫ B.map f = (Λ[n + 1, i].ι ≫ b₁) ≫ B.map f at hf
  let t₂ := t₁ ≫ A.map f
  let b₂ := b₁ ≫ B.map f
  have sq₂ : CommSq t₂ Λ[n + 1, i].ι (p.app m') b₂ :=
    ⟨by
      change (t₁ ≫ A.map f) ≫ p.app m' = Λ[n + 1, i].ι ≫ b₁ ≫ B.map f
      rw [Category.assoc, p.naturality, ← Category.assoc, hf, Category.assoc]⟩
  have hfill := (hp m' _ hι).sq_hasLift sq₂
  let ℓ := sq₂.lift
  refine ⟨⟨{ l := ℓ ≫ colimit.ι A m', fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, sq₂.fac_left]
    change (t₁ ≫ A.map f) ≫ colimit.ι A m' = t
    rw [Category.assoc, colimit.w, ht₁]
  · rw [Category.assoc, ι_colimMap, ← Category.assoc, sq₂.fac_right]
    change (b₁ ≫ B.map f) ≫ colimit.ι B m' = b
    rw [Category.assoc, colimit.w, hb₁]

end StableAdams.GammaSpaceHomotopyTheory
