module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Extension
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

theorem exists_basedEquiv_strictLocalization (S : Submonoid ℤ) (A : PtSp.{u}) (B : PtSp.{v})
    (e : A.carrier ≃ₜ B.carrier) (he : e A.base = B.base) :
    ∃ F : BasedHomotopyEquiv (LS S A) (LS S B) (lsBase S A) (lsBase S B),
      F.toFun.comp (eta S A) = (eta S B).comp ⟨e, e.continuous⟩ ∧
      F.invFun.comp (eta S B) = (eta S A).comp ⟨e.symm, e.symm.continuous⟩ := by
  have hei : e.symm B.base = A.base := (e.symm_apply_eq).2 he.symm
  obtain ⟨f, hf, hfe⟩ := StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality.exists_extension S (lsBase S B) A
    (isSLocalHigh_LS S B) ((eta S B).comp ⟨e, e.continuous⟩) (by
      change eta S B (e A.base) = lsBase S B
      rw [he, eta_base])
  obtain ⟨g, hg, hge⟩ := StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality.exists_extension S (lsBase S A) B
    (isSLocalHigh_LS S A) ((eta S A).comp ⟨e.symm, e.symm.continuous⟩) (by
      change eta S A (e.symm B.base) = lsBase S A
      rw [hei, eta_base])
  have leftEq : (g.comp f).comp (eta S A) = (ContinuousMap.id _).comp (eta S A) := by
    ext x
    change g (f (eta S A x)) = eta S A x
    have h₁ : f (eta S A x) = eta S B (e x) := DFunLike.congr_fun hfe x
    have h₂ : g (eta S B (e x)) = eta S A (e.symm (e x)) := DFunLike.congr_fun hge (e x)
    rw [h₁, h₂, e.symm_apply_apply]
  have rightEq : (f.comp g).comp (eta S B) = (ContinuousMap.id _).comp (eta S B) := by
    ext x
    change f (g (eta S B x)) = eta S B x
    have h₁ : g (eta S B x) = eta S A (e.symm x) := DFunLike.congr_fun hge x
    have h₂ : f (eta S A (e.symm x)) = eta S B (e (e.symm x)) := DFunLike.congr_fun hfe (e.symm x)
    rw [h₁, h₂, e.apply_symm_apply]
  obtain ⟨left⟩ := homotopicRel_of_comp_eta S (lsBase S A) A (isSLocalHigh_LS S A)
    (g₁ := g.comp f) (g₂ := ContinuousMap.id _) (by change g (f _) = _; rw [hf, hg])
    (by rw [leftEq]; exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩)
  obtain ⟨right⟩ := homotopicRel_of_comp_eta S (lsBase S B) B (isSLocalHigh_LS S B)
    (g₁ := f.comp g) (g₂ := ContinuousMap.id _) (by change f (g _) = _; rw [hg, hf])
    (by rw [rightEq]; exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩)
  exact ⟨⟨f, g, hf, hg, left, right⟩, hfe, hge⟩

end StableAdams.EvenPicardSpectrum.MayRectification
