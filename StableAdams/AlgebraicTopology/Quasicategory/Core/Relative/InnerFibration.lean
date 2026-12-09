module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MorphismProperty Limits
open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.SectionedFibrationClassification.Core

namespace StableAdams.PicardGammaSpace.RelativeCore

universe u

variable {E B : SSet.{u}} (p : E ⟶ B)

lemma simplex_edge (s : (relativeCore p : SSet.{u}) _⦋1⦌) :
    IsCoCartesian p (SSet.yonedaEquiv.symm s.1) := by
  have h := s.2 (𝟙 _)
  simpa only [op_id, Functor.map_id_apply] using h

lemma map_edge (e : Δ[1] ⟶ (relativeCore p : SSet.{u})) :
    IsCoCartesian p (e ≫ (relativeCore p).ι) := by
  have he : SSet.yonedaEquiv.symm (SSet.yonedaEquiv e).1 =
      e ≫ (relativeCore p).ι := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [← he]
  exact simplex_edge p (SSet.yonedaEquiv e)

def liftRelative {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ E)
    (hσ : ∀ e : (Δ[n] : SSet.{u}) _⦋1⦌,
      IsCoCartesian p (SSet.yonedaEquiv.symm (σ.app _ e))) :
    (Δ[n] : SSet.{u}) ⟶ (relativeCore p : SSet.{u}) :=
  Subcomplex.lift σ (by
    rintro U _ ⟨s, rfl⟩ α
    rw [← NatTrans.naturality_apply]
    exact hσ _)

@[reassoc (attr := simp)]
theorem liftRelative_ι {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ E)
    (hσ : ∀ e : (Δ[n] : SSet.{u}) _⦋1⦌,
      IsCoCartesian p (SSet.yonedaEquiv.symm (σ.app _ e))) :
    liftRelative p σ hσ ≫ (relativeCore p).ι = σ := rfl

theorem relativeCore_innerFibration [InnerFibration p] [B.Quasicategory] :
    InnerFibration ((relativeCore p).ι ≫ p) := by
  constructor
  intro A C j hj
  obtain @⟨n, i, h0, hn⟩ := hj
  constructor
  intro a b sq
  have := (mem_innerFibrations p) _ ⟨i, h0, hn⟩
  have sq' : CommSq (a ≫ (relativeCore p).ι) (horn (n + 2) i).ι p b :=
    ⟨by simpa only [Category.assoc] using sq.w⟩
  let σ := sq'.lift
  have hσ : (horn (n + 2) i).ι ≫ σ = a ≫ (relativeCore p).ι := sq'.fac_left
  have hedges : ∀ e : (Δ[n + 2] : SSet.{u}) _⦋1⦌,
      IsCoCartesian p (SSet.yonedaEquiv.symm (σ.app _ e)) := by
    have hhorn : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌)
        (he : e ∈ (horn.{u} (n + 2) i).obj _),
        IsCoCartesian p (SSet.yonedaEquiv.symm (σ.app _ e)) := by
      intro e he
      have heq : σ.app _ e = (a.app _ ⟨e, he⟩).1 :=
        congrArg (fun F => F.app _ ⟨e, he⟩) hσ
      rw [heq]
      exact simplex_edge p _
    intro e
    by_cases he : e ∈ (horn.{u} (n + 2) i).obj _
    · exact hhorn e he
    rcases n with _ | n
    · have hi : i = 1 := by
        fin_cases i
        · exact (lt_irrefl _ h0).elim
        · rfl
        · exact (lt_irrefl _ hn).elim
      subst i
      have hδ := edge_eq_δ_of_not_mem_horn (1 : Fin 3) e he
      let t := SSet.yonedaEquiv σ
      have hσt : σ = SSet.yonedaEquiv.symm t :=
        (SSet.yonedaEquiv.symm_apply_apply σ).symm
      have hsi : σ.app _ e = E.δ (1 : Fin 3) t := by
        rw [← stdSimplex.objEquiv.symm_apply_apply e, hδ, hσt]
        exact yonedaEquiv_symm_app_objEquiv_symm t (SimplexCategory.δ 1)
      have heMap : SSet.yonedaEquiv.symm (σ.app _ e) = stdSimplex.δ 1 ≫ σ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, hsi]
        exact SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) σ
      rw [heMap]
      apply CompFilt.isCoCartesian_comp p σ
      · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, hσ, ← Category.assoc]
        exact map_edge p _
      · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, hσ, ← Category.assoc]
        exact map_edge p _
    · exact absurd (edge_mem_horn_of_three (by omega) i e) he
  refine ⟨⟨{ l := liftRelative p σ hedges, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono (relativeCore p).ι, Category.assoc, liftRelative_ι, hσ]
  · rw [← Category.assoc, liftRelative_ι]
    exact sq'.fac_right

end StableAdams.PicardGammaSpace.RelativeCore
