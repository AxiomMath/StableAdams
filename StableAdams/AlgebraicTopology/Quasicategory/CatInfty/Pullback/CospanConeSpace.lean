module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.PathSpaceFibration
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.OverPoint
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.PositiveNormalFormULift
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.TerminalVertex
public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.EquivalenceEdge
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.CategoricalEquivalence

@[expose] public section

/-!
# The cospan face complex `0 → 2 ← 1`

`Kc` is the subcomplex `K = {0, 2} ∪ {1, 2} ⊆ Δ[2]`, which is the horn `Λ[2, 2]` (`Kc_eq`). A map
`d : K → Cat_∞ = N_hc(QCatObj)` is an ordered cospan `d(0) → d(2) ← d(1)` in `Cat_∞`.

A face of `Δ[2]` lies in `K` iff it is neither the whole simplex nor `{0, 1}` (`face_le_Kc_iff`).
Accordingly `adm_iff` describes the admissible pairs `SufCone.Adm Kc t B`, and the vertices `0` and
`1` are admissible with `B = ∅` (`adm0`, `adm1`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace DerPB

universe u

open SSet FunComplex QCat PW StableAdams.SectionedFibrationClassification.Core SufCone CubeNerve Binerve QCatEnr

/-! ### The cospan face complex -/

/-- **The ordered cospan face complex** `{0, 2} ∪ {1, 2} ⊆ Δ[2]` (`0 → 2 ← 1`). -/
abbrev Kc : (Δ[2] : SSet.{u + 1}).Subcomplex := stdSimplex.face {0, 2} ⊔ stdSimplex.face {1, 2}

lemma Kc_eq : Kc.{u} = Λ[2, 2] := horn₂₂.sq.sup_eq

lemma face_le_Kc_iff (S : Finset (Fin 3)) : stdSimplex.face S ≤ Kc.{u} ↔ S ≠ Finset.univ ∧ S ≠ {2}ᶜ := by
  rw [Kc_eq]
  exact face_le_horn_iff S 2

lemma adm_iff (t : Fin 3) (B : Finset (Fin 3)) :
    Adm Kc.{u} t B ↔ (∀ i ∈ B, i < t) ∧ insert t B ≠ Finset.univ ∧ insert t B ≠ {2}ᶜ :=
  ⟨fun h => ⟨h.lt, (face_le_Kc_iff _).1 h.face⟩, fun h => ⟨h.1, (face_le_Kc_iff _).2 h.2⟩⟩

lemma adm0 : Adm Kc.{u} 0 ∅ := (adm_iff _ _).2 (by decide)
lemma adm1 : Adm Kc.{u} 1 ∅ := (adm_iff _ _).2 (by decide)

variable (d : (Kc.{u} : SSet.{u + 1}) ⟶ hcNerve.{u, u + 1} QCatObj.{u})

end DerPB

end StableAdams.SectionedFibrationClassification

namespace StableAdams.SectionedFibrationClassification

namespace DerPB

universe u

open SSet FunComplex QCat PW StableAdams.SectionedFibrationClassification.Core SufCone CubeNerve Binerve QCatEnr

/-! ### Evaluation at the identity simplex -/

lemma yoneda_app {X : SSet.{u}} {m : SimplexCategory} (f : SSet.stdSimplex.obj m ⟶ X) :
    SSet.yonedaEquiv f = f.app _ (idS (op m)) := rfl

variable (d : (Kc.{u} : SSet.{u + 1}) ⟶ hcNerve.{u, u + 1} QCatObj.{u}) (A : QCatObj.{u})

variable {d A}

lemma idS_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) :
    (SSet.stdSimplex.map θ.unop).app V (idS V) = (SSet.stdSimplex.obj U.unop).map θ (idS U) := rfl

end DerPB

end StableAdams.SectionedFibrationClassification
