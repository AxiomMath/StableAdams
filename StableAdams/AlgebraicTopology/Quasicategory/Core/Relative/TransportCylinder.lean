module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.LeftFibration
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.SourceLift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification PrefixSlice

namespace StableAdams.PicardGammaSpace.RelativeCore

universe u

private lemma const_vertex {K : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K) :
    stdSimplex.σ 0 ≫ v = SSet.const (SSet.yonedaEquiv v) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply v, SSet.yonedaEquiv_symm_zero]
  exact SSet.comp_const _ _

private lemma d2s0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
  StableAdams.SectionedFibrationClassification.stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma d0s1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
  StableAdams.SectionedFibrationClassification.stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma d0s0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self stdSimplex (i := 0)
private lemma d1s0 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 0)
private lemma d1s1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self stdSimplex (i := 1)
private lemma d2s1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 1)

variable {E B K : SSet.{u}} (p : E ⟶ B) [InnerFibration p] [B.Quasicategory]
  [KanComplex K]

theorem cylinder_edge (h : K ⊗ Δ[1] ⟶ E)
    (hCart : ∀ x : K _⦋0⦌,
      IsCoCartesian p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ h))
    (a : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1]) :
    IsCoCartesian p (a ≫ h) := by
  let f := a ≫ fst K Δ[1]
  let g := a ≫ snd K Δ[1]
  let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ f)
  let y := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ g)
  let first : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] := lift (SSet.const x) (𝟙 _)
  let last : K ⟶ K ⊗ Δ[1] := lift (𝟙 _) (SSet.const y)
  let tri : (Δ[2] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
    lift (stdSimplex.σ 0 ≫ f) (stdSimplex.σ 1 ≫ g)
  have h2 : stdSimplex.δ 2 ≫ tri = g ≫ first := by
    apply CartesianMonoidalCategory.hom_ext
    · change stdSimplex.δ 2 ≫ tri ≫ fst _ _ = g ≫ first ≫ fst _ _
      simp only [tri, first, lift_fst]
      rw [← Category.assoc, d2s0, Category.assoc, const_vertex, SSet.comp_const]
    · change stdSimplex.δ 2 ≫ tri ≫ snd _ _ = g ≫ first ≫ snd _ _
      simp only [tri, first, lift_snd, Category.comp_id]
      rw [← Category.assoc, d2s1, Category.id_comp]
  have h0 : stdSimplex.δ 0 ≫ tri = f ≫ last := by
    apply CartesianMonoidalCategory.hom_ext
    · change stdSimplex.δ 0 ≫ tri ≫ fst _ _ = f ≫ last ≫ fst _ _
      simp only [tri, last, lift_fst, Category.comp_id]
      rw [← Category.assoc, d0s0, Category.id_comp]
    · change stdSimplex.δ 0 ≫ tri ≫ snd _ _ = f ≫ last ≫ snd _ _
      simp only [tri, last, lift_snd]
      rw [← Category.assoc, d0s1, Category.assoc, const_vertex, SSet.comp_const]
  have h1 : stdSimplex.δ 1 ≫ tri = a := by
    apply CartesianMonoidalCategory.hom_ext
    · change stdSimplex.δ 1 ≫ tri ≫ fst _ _ = f
      simp only [tri, lift_fst]
      rw [← Category.assoc, d1s0, Category.id_comp]
    · change stdSimplex.δ 1 ≫ tri ≫ snd _ _ = g
      simp only [tri, lift_snd]
      rw [← Category.assoc, d1s1, Category.id_comp]
  have hfirst : IsCoCartesian p (g ≫ first ≫ h) := by
    have H := edge_restrictions p (first ≫ h) (hCart x) (SSet.yonedaEquiv g)
    rwa [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at H
  have hlast : IsCoCartesian p (f ≫ last ≫ h) :=
    CompFilt.isCoCartesian_of_kan p (last ≫ h) f
  have H := CompFilt.isCoCartesian_comp p (tri ≫ h)
    (by rw [← Category.assoc, h2, Category.assoc]; exact hfirst)
    (by rw [← Category.assoc, h0, Category.assoc]; exact hlast)
  rwa [← Category.assoc, h1] at H

def cylinderLift (h : K ⊗ Δ[1] ⟶ E)
    (hCart : ∀ x : K _⦋0⦌,
      IsCoCartesian p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ h)) :
    K ⊗ Δ[1] ⟶ (relativeCore p : SSet.{u}) :=
  Subcomplex.lift h (by
    rintro U _ ⟨s, rfl⟩ α
    rw [← NatTrans.naturality_apply]
    have H := cylinder_edge p h hCart
      (SSet.yonedaEquiv.symm ((K ⊗ Δ[1] : SSet.{u}).map α.op s))
    rwa [SSet.yonedaEquiv_symm_comp] at H)

@[reassoc (attr := simp)]
theorem cylinderLift_ι (h : K ⊗ Δ[1] ⟶ E)
    (hCart : ∀ x : K _⦋0⦌,
      IsCoCartesian p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ h)) :
    cylinderLift p h hCart ≫ (relativeCore p).ι = h := rfl

end StableAdams.PicardGammaSpace.RelativeCore
