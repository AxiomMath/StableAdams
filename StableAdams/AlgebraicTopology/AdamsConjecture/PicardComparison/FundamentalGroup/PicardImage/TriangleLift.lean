module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FiberLift
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open StableAdams.SectionedFibrationClassification.QCat

private theorem allTriangleEdges {K : SSet.{1}} [K.Quasicategory] (σ : K _⦋2⦌)
    (h₂ : IsEquivEdge (SSet.Edge.mk' (K.δ 2 σ)))
    (h₀ : IsEquivEdge (SSet.Edge.mk' (K.δ 0 σ)))
    (θ : ⦋1⦌ ⟶ ⦋2⦌) : IsEquivEdge (SSet.Edge.mk' (K.map θ.op σ)) := by
  have h₁ := (Core.edges_two_of_three σ).1 h₂ h₀
  let a : Fin 3 := θ.toOrderHom 0
  let b : Fin 3 := θ.toOrderHom 1
  have hab : a ≤ b := θ.toOrderHom.monotone (by decide)
  by_cases h : a = b
  · have he : θ = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ a := by
      ext i : 3
      fin_cases i
      · rfl
      · exact h.symm
    rw [he, op_comp, Functor.map_comp_apply]
    exact Core.isEquivEdge_degen _
  · have hh : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
      have cases : ∀ a b : Fin 3, a ≤ b → a ≠ b →
          (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by decide
      exact cases a b hab h
    rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have he : θ = SimplexCategory.δ 2 := by
        ext i : 3
        fin_cases i
        · exact ha
        · exact hb
      exact he.symm ▸ h₂
    · have he : θ = SimplexCategory.δ 1 := by
        ext i : 3
        fin_cases i
        · exact ha
        · exact hb
      exact he.symm ▸ h₁
    · have he : θ = SimplexCategory.δ 0 := by
        ext i : 3
        fin_cases i
        · exact ha
        · exact hb
      exact he.symm ▸ h₀

private abbrev triangleVertex (j : Fin 3) : (Δ[2] : SSet.{1}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)

private theorem triangleVertex_surj : Function.Surjective triangleVertex := by
  intro z
  let θ := SSet.stdSimplex.objEquiv z
  refine ⟨θ.toOrderHom 0, SSet.stdSimplex.objEquiv.injective ?_⟩
  change SSet.stdSimplex.objEquiv.{1} (SSet.stdSimplex.objEquiv.{1}.symm
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ (θ.toOrderHom 0))) = θ
  rw [Equiv.apply_symm_apply]
  ext i : 3
  obtain rfl := Fin.fin_one_eq_zero i
  rfl

section Actual

variable (p : ℕ) [Fact p.Prime]

private abbrev Y := specY (WJp p)
private abbrev Y₁ := (Y p).obj (CoCart.pt 1)
private abbrev q := proj (Y p)
private abbrev hm := specJp_isSymMonPresentation p
private abbrev k := fiberIncl (Y p) (CoCart.pt 1)
private abbrev V := (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1) : SSet.{1})
private abbrev inc := (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι ≫
  InvertiblePresentation.inclusion (q p) (hm p)

private theorem unaryTriangle_edges (σ : (Y₁ p) _⦋2⦌)
    (h₂ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 2 σ)))
    (h₀ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 0 σ)))
    (e : (Δ[1] : SSet.{1}) ⟶ Δ[2]) :
    IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ SSet.yonedaEquiv.symm σ))) := by
  rw [SSet.yonedaEquiv_comp]
  exact allTriangleEdges σ h₂ h₀ (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv e))

theorem retainNativeUnaryTriangle (σ : (Y₁ p) _⦋2⦌)
    (h₂ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 2 σ)))
    (h₀ : IsEquivEdge (SSet.Edge.mk' ((Y₁ p).δ 0 σ)))
    (c : Fin 3 → (V p) _⦋0⦌)
    (hc : ∀ j, (inc p).app _ (c j) =
      (k p).app _ ((SSet.yonedaEquiv.symm σ).app _ (triangleVertex j))) :
    ∃ T : (Δ[2] : SSet.{1}) ⟶ V p,
      T ≫ inc p = SSet.yonedaEquiv.symm σ ≫ k p ∧
        ∀ j, T.app _ (triangleVertex j) = c j := by
  let F : (Δ[2] : SSet.{1}) ⟶ Y₁ p := SSet.yonedaEquiv.symm σ
  let H := unaryTriangle_edges p σ h₂ h₀
  let T := nativeUnaryRetain p F H (by
    intro z
    obtain ⟨j, rfl⟩ := triangleVertex_surj z
    have hv : vertexPredicate (q p) (hm p) (c j).val.val.val :=
      (TermFam.mem_full_zero_iff _).mp (c j).val.val.property
    convert hv using 1
    exact Subtype.ext (hc j).symm)
  have hT : T ≫ inc p = F ≫ k p := nativeUnaryRetain_inclusion p F H _
  refine ⟨T, hT, fun j ↦ ?_⟩
  letI : Mono (inc p) := by
    unfold inc InvertiblePresentation.inclusion
    infer_instance
  apply (CategoryTheory.mono_iff_injective ((inc p).app (op ⦋0⦌))).1 inferInstance
  exact (congrArg (fun m : (Δ[2] : SSet.{1}) ⟶ _ ↦ m.app _ (triangleVertex j)) hT).trans
    (hc j).symm


private theorem face_of_common_image {A B C : SSet.{1}} (f : A ⟶ C) [Mono f] (g : B ⟶ C)
    (t : A _⦋2⦌) (s : B _⦋2⦌) (ht : f.app _ t = g.app _ s)
    (i : Fin 3) (e : A _⦋1⦌) (he : f.app _ e = g.app _ (B.δ i s)) :
    A.δ i t = e := by
  let δ := (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).op
  apply (CategoryTheory.mono_iff_injective (f.app (op ⦋1⦌))).1 inferInstance
  exact (NatTrans.naturality_apply f δ t).trans
    ((congrArg (C.map δ) ht).trans ((NatTrans.naturality_apply g δ s).symm.trans he.symm))

set_option maxHeartbeats 1000000 in
theorem retainNativeUnaryTriangle_face (σ : (Y₁ p) _⦋2⦌)
    (T : (Δ[2] : SSet.{1}) ⟶ V p)
    (hT : T ≫ inc p = SSet.yonedaEquiv.symm σ ≫ k p)
    (i : Fin 3) (e : (V p) _⦋1⦌)
    (he : (inc p).app (op ⦋1⦌) e = (k p).app (op ⦋1⦌) ((Y₁ p).δ i σ)) :
    (V p).δ i (SSet.yonedaEquiv T) = e := by
  letI : Mono (inc p) := by
    unfold inc InvertiblePresentation.inclusion
    infer_instance
  have hσ : (inc p).app _ (SSet.yonedaEquiv T) = (k p).app _ σ := by
    rw [← SSet.yonedaEquiv_comp, hT, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact face_of_common_image (inc p) (k p) (SSet.yonedaEquiv T) σ hσ i e he

end Actual

end StableAdams.EvenPicardSpectrum.MayRectification
