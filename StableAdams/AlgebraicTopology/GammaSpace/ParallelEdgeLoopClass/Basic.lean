module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.PrismConjugation
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Naturality
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgePathPresentation
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.PicardFundamentalGroup
open StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def realizedEdge {K : SSet.{u}} {a b : K _⦋0⦌} (e : K.Edge a b) :
    Path (vertex a) (vertex b) :=
  edgePath e.edge (edge_vtx₀ e.edge e.src_eq) (edge_vtx₁ e.edge e.tgt_eq)

theorem realizedEdge_map {K L : SSet.{u}} (f : K ⟶ L) {a b : K _⦋0⦌} (e : K.Edge a b) :
    ((realizedEdge e).map (SSet.toTop.map f).hom.continuous).cast
      (vertex_app f a).symm (vertex_app f b).symm = realizedEdge (e.map f) := by
  apply Path.ext
  funext t
  change (SSet.toTop.map f).hom (simplex e.edge (segP 0 1 t)) =
    simplex (f.app (op ⦋1⦌) e.edge) (segP 0 1 t)
  rw [EdgePathPresentation.EdgePres.simplex_naturality] <;> rfl

def positiveEdgeCut {K : SSet.{u}} {a b : K _⦋0⦌} (e₀ e₁ : K.Edge a b) :
    Path (vertex b) (vertex b) :=
  (realizedEdge e₀).symm.trans (realizedEdge e₁)

theorem positiveEdgeCut_map {K L : SSet.{u}} (f : K ⟶ L) {a b : K _⦋0⦌}
    (e₀ e₁ : K.Edge a b) :
    ((positiveEdgeCut e₀ e₁).map (SSet.toTop.map f).hom.continuous).cast
      (vertex_app f b).symm (vertex_app f b).symm = positiveEdgeCut (e₀.map f) (e₁.map f) := by
  unfold positiveEdgeCut
  rw [Path.map_trans, ← Path.map_symm, Path.cast_trans _ _ (vertex_app f b).symm
    (vertex_app f a).symm (vertex_app f b).symm, Path.cast_symm, realizedEdge_map, realizedEdge_map] <;> rfl

theorem positiveEdgeCut_same {K : SSet.{u}} {a b : K _⦋0⦌} (e : K.Edge a b) :
    FundamentalGroup.fromPath ⟦positiveEdgeCut e e⟧ = 1 := by
  let q := realizedEdge e
  let i : FundamentalGroupoid.mk (vertex a) ≅ FundamentalGroupoid.mk (vertex b) :=
    (Groupoid.isoEquivHom _ _).symm ⟦q⟧
  apply End.ext
  change i.inv ≫ i.hom = 𝟙 _
  exact i.inv_hom_id

end StableAdams.EvenPicardSpectrum.MayRectification
