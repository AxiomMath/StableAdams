module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.CospanConeSpace
public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.EdgeFaces
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every pair of maps `a : E → S ← F : b` is a cospan in `Cat_∞`

For quasicategories `E, F, S` (objects of `Cat_∞`) and ordinary maps `a : E → S`, `b : F → S`, the
map `cospanD a b : K = {0, 2} ∪ {1, 2} → Cat_∞` glues the edges `edgeOf a`, `edgeOf b` along their
common target (`K = Λ[2, 2]` is the pushout of two copies of `Δ[1]` over `{2}`); the two edges have
the same target vertex by `edge_w`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace DerPB

universe u

open SSet FunComplex QCat PW StableAdams.SectionedFibrationClassification.Core SufCone CubeNerve Binerve QCatEnr

variable {E F S : QCatObj.{u}} (a : E ⟶ S) (b : F ⟶ S)

lemma edge_w : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (edgeOf a).edge =
    SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm (edgeOf b).edge := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, (edgeOf a).tgt_eq,
    (edgeOf b).tgt_eq]

/-- **The cospan `E → S ← F` of `a`, `b` in `Cat_∞`.** -/
noncomputable def cospanD : (Kc.{u} : SSet.{u + 1}) ⟶ hcNerve.{u, u + 1} QCatObj.{u} :=
  Subcomplex.homOfLE (le_of_eq Kc_eq) ≫
    horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm (edgeOf a).edge) (SSet.yonedaEquiv.symm (edgeOf b).edge) (edge_w a b)

end DerPB

end StableAdams.SectionedFibrationClassification
