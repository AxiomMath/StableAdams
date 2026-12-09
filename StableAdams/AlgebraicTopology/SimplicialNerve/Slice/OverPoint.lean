module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Enrichment
public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.FaceComplexIntervalMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The point suffix

Here `K = ⊤ ⊆ Δ[0]` (the point face complex) and `d : K → N_hc 𝒞` is an arbitrary map; its unique
vertex object is `S = ob ⊤ d 0` (`ptObj d`), read off at the vertex face (`ptVert`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufLim

universe u

open SSet CubeNerve Binerve SufCone QCatEnr FunComplex

/-! ### The point suffix -/

variable (d : ((⊤ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}) ⟶ hcNerve.{u, u + 1} QCatObj.{u})

lemma ptVert : SSet.stdSimplex.face {(0 : Fin 1)} ≤ (⊤ : (Δ[0] : SSet.{u + 1}).Subcomplex) := le_top

/-- **The object `S` picked by `d`.** -/
abbrev ptObj : QCatObj.{u} := ob (⊤ : (Δ[0] : SSet.{u + 1}).Subcomplex) d 0 ptVert

variable {d}

variable (d)

variable {d}

variable {E F : QCatObj.{u}} (p : E.X ⟶ (ptObj d).X) (q : F.X ⟶ (ptObj d).X)

end SufLim

end StableAdams.SectionedFibrationClassification
