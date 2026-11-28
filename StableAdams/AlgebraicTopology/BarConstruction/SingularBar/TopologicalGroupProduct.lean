module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.FiniteCovering
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular bar of a product group

The map `B_sing (G × H) ⟶ B_sing G × B_sing H` induced by the two projection homomorphisms is an
isomorphism of simplicial sets: a singular simplex of the nerve level `N_n(*, G × H) ≅ (G × H)ⁿ` is
the same as a pair of singular simplices of `Gⁿ` and `Hⁿ`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory StableAdams.SectionedFibrationClassification Opposite
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] [SequentialSpace (G × H)]

/-- Singular simplices of a bar as continuous maps. -/
abbrev barEvalG (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [SequentialSpace K] [T2Space K] (Δ : SimplexCategoryᵒᵖ) :=
  TopCat.toSSetObjEquivSet ((barCat K).internalNerve.obj Δ) Δ

/-- The comparison map `B_sing (G × H) ⟶ B_sing G × B_sing H`. -/
def prodBarMap : singBar (G × H) ⟶ singBar G ⊗ singBar H :=
  lift (singBarMap (MonoidHom.fst G H) continuous_fst) (singBarMap (MonoidHom.snd G H) continuous_snd)

lemma barLevel_ext {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [SequentialSpace K] [T2Space K] {n : ℕ} (F F' : (barCat K).Level n)
    (h : ((pointAction K).ofLevel F).2 = ((pointAction K).ofLevel F').2) : F = F' := by
  rw [← (pointAction K).toLevel_ofLevel F, ← (pointAction K).toLevel_ofLevel F']
  exact congrArg _ (Prod.ext (Subsingleton.elim _ _) h)

/-- The pairing of two bar simplices, as a continuous map to the levels of the product bar. -/
def prodLiftMap {Δ : SimplexCategoryᵒᵖ} (x : (singBar G).obj Δ) (y : (singBar H).obj Δ) :
    C(SimpDom Δ, (barCat (G × H)).Level Δ.unop.len) where
  toFun t := (pointAction (G × H)).toLevel (PUnit.unit, fun i =>
    (((pointAction G).ofLevel (barEvalG G Δ x t)).2 i, ((pointAction H).ofLevel (barEvalG H Δ y t)).2 i))
  continuous_toFun := by
    have fx := (pointAction G).continuous_ofLevel.comp (barEvalG G Δ x).continuous
    have fy := (pointAction H).continuous_ofLevel.comp (barEvalG H Δ y).continuous
    have gx : Continuous fun t : SimpDom Δ =>
        ((pointAction G).ofLevel (barEvalG G Δ x t)).2 :=
      continuous_snd.comp (continuous_kspace_val.comp fx)
    have gy : Continuous fun t : SimpDom Δ =>
        ((pointAction H).ofLevel (barEvalG H Δ y t)).2 :=
      continuous_snd.comp (continuous_kspace_val.comp fy)
    have h2 : Continuous fun t : SimpDom Δ => (show KSpace (PUnit.{u + 1} × (Fin Δ.unop.len → G × H))
        from (PUnit.unit, fun i => (((pointAction G).ofLevel (barEvalG G Δ x t)).2 i,
          ((pointAction H).ofLevel (barEvalG H Δ y t)).2 i))) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (PUnit.{u + 1} × (Fin Δ.unop.len → G × H)) _).1
        (continuous_const.prodMk (continuous_pi fun i =>
          ((continuous_apply i).comp gx).prodMk ((continuous_apply i).comp gy)))
    exact (pointAction (G × H)).continuous_toLevel.comp h2

theorem prodBarMap_app_bijective (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective ((prodBarMap (G := G) (H := H)).app Δ) := by
  constructor
  · intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply (barEvalG (G × H) Δ).injective
    ext t
    apply barLevel_ext
    funext i
    have e1 := congrArg (fun z => ((pointAction G).ofLevel (barEvalG G Δ z t)).2 i) h1
    have e2 := congrArg (fun z => ((pointAction H).ofLevel (barEvalG H Δ z t)).2 i) h2
    exact Prod.ext e1 e2
  · rintro ⟨x, y⟩
    refine ⟨(barEvalG (G × H) Δ).symm (prodLiftMap x y), ?_⟩
    refine Prod.ext ?_ ?_
    · apply (barEvalG G Δ).injective
      ext t
      apply barLevel_ext
      change (fun i => (((pointAction (G × H)).ofLevel ((pointAction (G × H)).toLevel _)).2 i).1) = _
      rw [(pointAction (G × H)).ofLevel_toLevel]
      rfl
    · apply (barEvalG H Δ).injective
      ext t
      apply barLevel_ext
      change (fun i => (((pointAction (G × H)).ofLevel ((pointAction (G × H)).toLevel _)).2 i).2) = _
      rw [(pointAction (G × H)).ofLevel_toLevel]
      rfl

instance : IsIso (prodBarMap (G := G) (H := H)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  exact (isIso_iff_bijective _).2 (prodBarMap_app_bijective Δ)

/-- **The singular bar of a product**: `B_sing (G × H) ≅ B_sing G × B_sing H`. -/
def singBarProdIso : singBar (G × H) ≅ singBar G ⊗ singBar H := asIso prodBarMap

/-- A continuous isomorphism of groups induces an isomorphism of singular bars. -/
def singBarIsoOfMulEquiv (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm) :
    singBar G ≅ singBar H where
  hom := singBarMap e.toMonoidHom he
  inv := singBarMap e.symm.toMonoidHom he'
  hom_inv_id := (singBarMap_comp _ he _ he').symm.trans
    ((singBarMap_congr (by ext; simp) _ continuous_id).trans singBarMap_id)
  inv_hom_id := (singBarMap_comp _ he' _ he).symm.trans
    ((singBarMap_congr (by ext; simp) _ continuous_id).trans singBarMap_id)

end StableAdams.ConnectiveComplexKTheory
