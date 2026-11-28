module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.CospanConeSpace
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.VertexOfCone
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The join edges from the apex to the cospan vertices

For the cospan shape `K = {0, 2} ∪ {1, 2}` (`Kc`) and `L = Δ[0] ⋆ K`, `legEdge` is the join edge
`ε_t : Δ[1] → L` from the apex to a cospan vertex `t` with `SufCone.Adm Kc t ∅`. It is the edge
`legHom t` of `Δ[0] ⋆ Δ[2]` from the apex to `t`, which lies in `L` (`legHom_mem`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace IterPB3

universe u

open SSet QCat QCatEnr DerPB FunComplex OrdJoin ProductCone StableAdams.GammaSpaceHomotopyTheory CubeNerve Binerve

/-! ### The join edges from the apex -/

/-- The edge `apex → t` of `Δ[0] ⋆ Δ[2]`. -/
def legHom (t : Fin 3) : ⦋1⦌ ⟶ ⦋0 + 1 + 2⦌ :=
  SimplexCategory.mkOfLe (SufCone.apex 2) (SufCone.sf t) (SufCone.apex_lt_sf t).le

lemma legHom_zero (t : Fin 3) : (legHom t).toOrderHom 0 = SufCone.apex 2 := rfl

lemma legHom_one (t : Fin 3) : (legHom t).toOrderHom 1 = SufCone.sf t := rfl

lemma legHom_mem {t : Fin 3} (h : SufCone.Adm Kc.{u} t ∅) :
    stdSimplex.objEquiv.symm (legHom t) ∈ (SufCone.LK Kc.{u}).obj (op ⦋1⦌) :=
  SufCone.mem_of_face _ _ _ (SufCone.IAdm.cone h).face fun k => by
    fin_cases k
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- **The join edge** `ε_t : Δ[1] → L = Δ[0] ⋆ K` from the apex to the cospan vertex `t`. -/
noncomputable def legEdge {t : Fin 3} (h : SufCone.Adm Kc.{u} t ∅) : (Δ[1] : SSet.{u + 1}) ⟶ L Kc.{u} :=
  SSet.yonedaEquiv.symm (⟨stdSimplex.objEquiv.symm (legHom t), legHom_mem h⟩ : (L Kc.{u}) _⦋1⦌)

end IterPB3

end StableAdams.SectionedFibrationClassification
