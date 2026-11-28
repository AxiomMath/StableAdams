module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Basic
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.PicardFundamentalGroup StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def cutLoopEdge {K : SSet.{u}} {x : K _⦋0⦌}
    (s : (Core.LMap x x) _⦋0⦌) : K.Edge x x :=
  SSet.Edge.mk s.val (by
    change K.map (SimplexCategory.δ (1 : Fin 2)).op s.val = x
    rw [δ_one_eq_const]
    exact s.2.1) (s.2.2.trans (const_zero_zero x))

theorem positiveEdgeCut_class_of_comp {K : SSet.{u}} [K.Quasicategory] {a b : K _⦋0⦌}
    (e₀ e₁ : K.Edge a b) (l : K.Edge b b) (h : cls e₀ ≫ cls l = cls e₁) :
    FundamentalGroup.fromPath ⟦positiveEdgeCut e₀ e₁⟧ =
      FundamentalGroup.fromPath ⟦realizedEdge l⟧ := by
  obtain ⟨t⟩ := (tri_iff e₀ l e₁).2 h
  let τ := t.simplex
  have ha : simplex τ (vtx 0) = vertex a := by
    have h₀ := vtx_face t.simplex 2 0
    rw [t.d₂] at h₀
    exact h₀.symm.trans (edge_vtx₀ _ e₀.src_eq)
  have hb : simplex τ (vtx 1) = vertex b := by
    have h₁ := vtx_face t.simplex 2 1
    rw [t.d₂] at h₁
    exact h₁.symm.trans (edge_vtx₁ _ e₀.tgt_eq)
  have hc : simplex τ (vtx 2) = vertex b := by
    have h₂ := vtx_face t.simplex 0 1
    rw [t.d₀] at h₂
    exact h₂.symm.trans (edge_vtx₁ _ l.tgt_eq)
  have hl : realizedEdge e₀ = (ePath (simplex τ) 0 1).cast ha.symm hb.symm := by
    apply Path.ext
    funext s
    change ePath (simplex e₀.edge) 0 1 s = _
    rw [← t.d₂]
    exact congrFun (ePath_face₂ τ) s
  have hr : realizedEdge l = (ePath (simplex τ) 1 2).cast hb.symm hc.symm := by
    apply Path.ext
    funext s
    change ePath (simplex l.edge) 0 1 s = _
    rw [← t.d₀]
    exact congrFun (ePath_face₀ τ) s
  have hd : realizedEdge e₁ = (ePath (simplex τ) 0 2).cast ha.symm hc.symm := by
    apply Path.ext
    funext s
    change ePath (simplex e₁.edge) 0 1 s = _
    rw [← t.d₁]
    exact congrFun (ePath_face₁ τ) s
  have ht : (realizedEdge e₁).Homotopic ((realizedEdge e₀).trans (realizedEdge l)) :=
    by simpa only [← hd, ← hl, ← hr] using triangle_homotopic τ ha hb hc
  let i : FundamentalGroupoid.mk (vertex a) ≅ FundamentalGroupoid.mk (vertex b) :=
    (Groupoid.isoEquivHom _ _).symm ⟦realizedEdge e₀⟧
  let l' : FundamentalGroupoid.mk (vertex b) ⟶ FundamentalGroupoid.mk (vertex b) :=
    ⟦realizedEdge l⟧
  have hh : (⟦realizedEdge e₁⟧ : FundamentalGroupoid.mk (vertex a) ⟶
      FundamentalGroupoid.mk (vertex b)) = i.hom ≫ l' := Quotient.sound ht
  apply End.ext
  change i.inv ≫ (⟦realizedEdge e₁⟧ : FundamentalGroupoid.mk (vertex a) ⟶
    FundamentalGroupoid.mk (vertex b)) = l'
  rw [hh, i.inv_hom_id_assoc]

end StableAdams.EvenPicardSpectrum.MayRectification
