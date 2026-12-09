module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.InnerFibration
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Cancellation
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Core.Components
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.EndpointCylinder
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MorphismProperty Limits
open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.SectionedFibrationClassification.Core

namespace StableAdams.PicardGammaSpace.RelativeCore

universe u

variable {E B : SSet.{u}} (p : E ⟶ B)

lemma edge_restrictions [InnerFibration p] [B.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ E) (he : IsCoCartesian p e) :
    ∀ t : (Δ[1] : SSet.{u}) _⦋1⦌,
      IsCoCartesian p (SSet.yonedaEquiv.symm (e.app _ t)) := by
  intro t
  rcases lt_or_eq_of_le ((stdSimplex.objEquiv t).toOrderHom.monotone
      (show (0 : Fin 2) ≤ 1 by decide)) with hlt | heq
  · have hid : stdSimplex.objEquiv t = 𝟙 _ := by
      have hlt' := Fin.lt_def.1 hlt
      have b1 := ((stdSimplex.objEquiv t).toOrderHom 1).isLt
      ext k : 3
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · exact Fin.ext (by change _ = 0; simp only [SimplexCategory.len_mk] at b1; omega)
      · exact Fin.ext (by change _ = 1; simp only [SimplexCategory.len_mk] at b1; omega)
    have ht : t = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
      apply stdSimplex.objEquiv.injective
      exact hid
    rw [ht, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.symm_apply_apply]
    exact he
  · rw [degen_edge t heq]
    change IsCoCartesian p (SSet.yonedaEquiv.symm
      (e.app _ ((Δ[1] : SSet.{u}).map (SimplexCategory.σ 0).op _)))
    rw [NatTrans.naturality_apply]
    let v := e.app (op ⦋0⦌) (stdSimplex.const 1
      ((stdSimplex.objEquiv t).toOrderHom 0) (op ⦋0⦌))
    have hv : SSet.yonedaEquiv.symm (E.σ 0 v) =
        stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm v := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      simpa only [Equiv.apply_symm_apply, SimplicialObject.σ_def, CosimplicialObject.σ] using
        SSet.yonedaEquiv_naturality (SimplexCategory.σ 0) (SSet.yonedaEquiv.symm v)
    change IsCoCartesian p (SSet.yonedaEquiv.symm (E.σ 0 v))
    rw [hv]
    exact CompFilt.isCoCartesian_of_kan p (SSet.yonedaEquiv.symm v) (stdSimplex.σ 0)

def coCartesianEdgeLift [InnerFibration p] [B.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ E) (he : IsCoCartesian p e) :
    (Δ[1] : SSet.{u}) ⟶ (relativeCore p : SSet.{u}) :=
  liftRelative p e (edge_restrictions p e he)

@[reassoc (attr := simp)]
theorem coCartesianEdgeLift_ι [InnerFibration p] [B.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ E) (he : IsCoCartesian p e) :
    coCartesianEdgeLift p e he ≫ (relativeCore p).ι = e := rfl

theorem relativeCore_zeroHorn [B.Quasicategory]
    (hp : CoCart.IsCoCartesianFibration p)
    (N : ℕ) (hN : 2 ≤ N)
    (a : (horn.{u} N 0 : SSet.{u}) ⟶ (relativeCore p : SSet.{u}))
    (b : (Δ[N] : SSet.{u}) ⟶ B)
    (hab : a ≫ (relativeCore p).ι ≫ p = (horn N 0).ι ≫ b) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ (relativeCore p : SSet.{u}),
      (horn N 0).ι ≫ l = a ∧ l ≫ (relativeCore p).ι ≫ p = b := by
  let := hp.1
  have hfirst : IsCoCartesian p (hornEdge N hN ≫ a ≫ (relativeCore p).ι) := by
    simpa only [Category.assoc] using map_edge p (hornEdge N hN ≫ a)
  obtain ⟨σ, hσ, hσp⟩ := (isCoCartesian_iff p _).1 hfirst N hN
    (a ≫ (relativeCore p).ι) b hab rfl
  have hedges : ∀ e : (Δ[N] : SSet.{u}) _⦋1⦌,
      IsCoCartesian p (SSet.yonedaEquiv.symm (σ.app _ e)) := by
    intro e
    by_cases he : e ∈ (horn.{u} N 0).obj _
    · have heq : σ.app _ e = (a.app _ ⟨e, he⟩).1 :=
        congrArg (fun F => F.app _ ⟨e, he⟩) hσ
      rw [heq]
      exact simplex_edge p _
    · by_cases h3 : 3 ≤ N
      · exact absurd (edge_mem_horn_of_three h3 0 e) he
      · have h2 : N = 2 := by omega
        subst N
        have hδ := edge_eq_δ_of_not_mem_horn (0 : Fin 3) e he
        let t := SSet.yonedaEquiv σ
        have hσt : σ = SSet.yonedaEquiv.symm t :=
          (SSet.yonedaEquiv.symm_apply_apply σ).symm
        have hsi : σ.app _ e = E.δ (0 : Fin 3) t := by
          rw [← stdSimplex.objEquiv.symm_apply_apply e, hδ, hσt]
          exact yonedaEquiv_symm_app_objEquiv_symm t (SimplexCategory.δ 0)
        have heMap : SSet.yonedaEquiv.symm (σ.app _ e) = stdSimplex.δ 0 ≫ σ := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, hsi]
          exact SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) σ
        rw [heMap]
        apply CoCartesianCancellation.cancel_of_coCartesianFibration p hp σ
        · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hσ,
            ← Category.assoc]
          exact map_edge p _
        · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hσ,
            ← Category.assoc]
          exact map_edge p _
  refine ⟨liftRelative p σ hedges, ?_, ?_⟩
  · rw [← cancel_mono (relativeCore p).ι, Category.assoc, liftRelative_ι, hσ]
  · rw [← Category.assoc, liftRelative_ι]
    exact hσp

theorem relativeCore_leftFibration [B.Quasicategory]
    (hp : CoCart.IsCoCartesianFibration p) :
    leftFibrations ((relativeCore p).ι ≫ p) := by
  let := hp.1
  intro A C j hj
  obtain @⟨n, i, hi⟩ := hj
  rcases n with _ | n
  · have hi0 : i = 0 := by fin_cases i <;> simp_all
    subst i
    constructor
    intro a b sq
    let iso : (Δ[0] : SSet.{u}) ≅ (horn.{u} 1 0 : SSet.{u}) :=
      stdSimplex.faceSingletonIso (0 : Fin 2) ≪≫ Subcomplex.eqToIso horn_one_zero.symm
    have hι : iso.hom ≫ (horn 1 0).ι = stdSimplex.δ 1 :=
      stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ
    obtain ⟨e, hsrc, hep, he⟩ := hp.2 b (iso.hom ≫ a ≫ (relativeCore p).ι) (by
      rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, hι])
    refine ⟨⟨{ l := coCartesianEdgeLift p e he, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← cancel_mono (relativeCore p).ι, Category.assoc, coCartesianEdgeLift_ι,
        ← cancel_epi iso.hom, ← Category.assoc, hι, hsrc]
    · rw [← Category.assoc, coCartesianEdgeLift_ι]
      exact hep
  · by_cases hi0 : i = 0
    · subst i
      constructor
      intro a b sq
      obtain ⟨l, hl, hlp⟩ := relativeCore_zeroHorn p hp (n + 2) (by omega) a b sq.w
      exact ⟨⟨{ l := l, fac_left := hl, fac_right := hlp }⟩⟩
    · have := relativeCore_innerFibration p
      exact (mem_innerFibrations ((relativeCore p).ι ≫ p)) _ ⟨i,
        Fin.pos_iff_ne_zero.mpr hi0, hi⟩

end StableAdams.PicardGammaSpace.RelativeCore
