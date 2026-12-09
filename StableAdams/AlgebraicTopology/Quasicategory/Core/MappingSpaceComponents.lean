module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.FullKanComplex
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.FullMappingSpaceKanInstance
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.ComponentSelection
public import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.UnionOfComponents
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.CurryEvaluation
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedReplete
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CompSel StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.QCat
open StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.SectionedFibrationClassification.MarkedFun

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture.CoreMappingComponents
universe u
variable {T : SSet.{u}} [T.Quasicategory] (x y : (core T : SSet.{u}) _⦋0⦌)
private abbrev F := FMap x.1 y.1
private abbrev incl := fmapPost (core T).ι x y
private abbrev ev := FMapIncl x.1 y.1
private abbrev marked (w : (F x y) _⦋0⦌) :=
  IsMarked (Δ[1] : SSet.{u}) Set.univ T ((ev x y).app _ w)

private def P : Set (F x y).π₀ :=
  Set.ofPred <| SSet.π₀.lift (marked x y) (by
    intro a b e
    let F' := ev x y
    letI := FMap_kanComplex x.1 y.1
    have h := replete (Δ[1] : SSet.{u}) Set.univ T (F'.app _ e.edge)
      (isEquivEdge_of_kan F' e.edge)
    apply propext
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, e.src_eq, e.tgt_eq] at h
    exact h)

private theorem marked_face {U : SimplexCategoryᵒᵖ} (f : (F x y).obj U)
    (hf : f ∈ (compSub (P x y)).obj U) (t : ⦋0⦌ ⟶ U.unop) :
    marked x y ((F x y).map t.op f) := by
  change π₀.mk ((F x y).map t.op f) ∈ P x y
  rw [← v0_zero ((F x y).map t.op f), comp_v0_map']
  exact hf

private theorem endpoint_edge {U : SimplexCategoryᵒᵖ} (f : (F x y).obj U)
    (i : Fin 2) (t : (stdSimplex.obj U.unop) _⦋1⦌) (z : T _⦋0⦌)
    (h : endIncl _ i ≫ f.1 = SSet.const z) :
    f.1.app _ (t, DerPB.dI i) = T.σ 0 z := by
  have e : (SSet.stdSimplex.map (SimplexCategory.const U.unop ⦋1⦌ i)).app _ t = DerPB.dI i := by
    apply stdSimplex.objEquiv.injective
    ext k : 3
    rfl
  rw [← e]
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) t
  change f.1.app _ (t, _) = T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z at h'
  rwa [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from by ext k : 3; exact Subsingleton.elim _ _] at h'

private theorem simplex_edges {U : SimplexCategoryᵒᵖ} (f : (F x y).obj U)
    (hf : f ∈ (compSub (P x y)).obj U) (w : (stdSimplex.obj U.unop ⊗ Δ[1]) _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' (f.1.app _ w)) := by
  let Q := (β_ (Δ[1] : SSet.{u}) (stdSimplex.obj U.unop)).hom ≫ f.1
  apply DerPB.square_edges Q _ _ (w.2,w.1)
  · intro i t
    fin_cases i
    · change IsEquivEdge (SSet.Edge.mk' (f.1.app _ (t, DerPB.dI 0)))
      rw [endpoint_edge x y f 0 t x.1 f.2.1]
      exact isEquivEdge_degen _
    · change IsEquivEdge (SSet.Edge.mk' (f.1.app _ (t, DerPB.dI 1)))
      rw [endpoint_edge x y f 1 t y.1 f.2.2]
      exact isEquivEdge_degen _
  · intro t
    exact marked_face x y f hf (stdSimplex.objEquiv t) DerPB.ι1 trivial

private theorem incl_mem {U : SimplexCategoryᵒᵖ} (f : (FMap x y).obj U) :
    (incl x y).app U f ∈ (compSub (P x y)).obj U := by
  change marked x y (v0 ((incl x y).app U f))
  rw [v0_map (incl x y) f]
  intro w _
  let v := v0 f
  let edge := onEdge (Δ[1] : SSet.{u}) (core T : SSet.{u}) ((FMapIncl x y).app _ v) w
  have h := edge.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h

private def liftSimplex {U : SimplexCategoryᵒᵖ} (f : (compSub (P x y)).obj U) : (FMap x y).obj U := by
  let g := DerPB.toCore f.1.1 (simplex_edges x y f.1 f.2)
  refine ⟨g, ?_, ?_⟩
  · apply (cancel_mono (core T).ι).1
    rw [Category.assoc, DerPB.toCore_ι, SSet.const_comp]
    exact f.1.2.1
  · apply (cancel_mono (core T).ι).1
    rw [Category.assoc, DerPB.toCore_ι, SSet.const_comp]
    exact f.1.2.2

private theorem incl_injective (U : SimplexCategoryᵒᵖ) : Function.Injective ((incl x y).app U) := by
  intro f g e
  apply Subtype.ext
  exact (cancel_mono (core T).ι).1 (congrArg Subtype.val e)

def coreFMapComponentIso : FMap x y ≅ (compSub (P x y) : SSet.{u}) where
  hom := Subcomplex.lift (incl x y) (by rintro U _ ⟨f,rfl⟩; exact incl_mem x y f)
  inv := {
    app U := ↾(liftSimplex x y)
    naturality U V θ := by
      apply ConcreteCategory.hom_ext
      intro f
      apply incl_injective x y V
      exact ((incl x y).naturality_apply θ (liftSimplex x y f)).symm }
  hom_inv_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
    apply incl_injective x y U
    rfl
  inv_hom_id := by
    ext U : 2
    rfl

theorem coreFMapComponentIso_ι :
    (coreFMapComponentIso x y).hom ≫ (compSub (P x y)).ι = fmapPost (core T).ι x y := rfl

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

theorem coreFMapComponent_mapπ_bijective (v : (FMap x y) _⦋0⦌) (n : ℕ) :
    letI := core_kanComplex (X := T)
    letI := FMap_kanComplex x y
    letI := FMap_kanComplex x.1 y.1
    Function.Bijective (mapπ (n := n+1) (incl x y) (rfl : (incl x y).app _ v = _)) := by
  letI := core_kanComplex (X := T)
  letI := FMap_kanComplex x y
  letI := FMap_kanComplex x.1 y.1
  let g := (coreFMapComponentIso x y).hom
  let i := (compSub (P x y)).ι
  let w := g.app _ v
  have hg := KanQuillen.Milnor.bijective_mapπ_of_iso (n := n+1) (coreFMapComponentIso x y) (rfl : g.app _ v = w)
  have hi := compSub_mapπ_bijective (P x y) w n
  have h := hi.comp hg
  have e : mapπ (n := n+1) (incl x y) (rfl : (incl x y).app _ v = _) =
      (mapπ i (rfl : i.app _ w = _)) ∘ (mapπ g (rfl : g.app _ v = w)) := by
    funext a
    exact (mapπ_comp g i rfl rfl a).symm
  exact (congrArg Function.Bijective e).mpr h

theorem coreFMapComponent_real_bijective (v : (FMap x y) _⦋0⦌) (n : ℕ) :
    Function.Bijective (realVertexMapPi (fmapPost (core T).ι x y) v (n+1)) := by
  letI := core_kanComplex (X := T)
  letI := FMap_kanComplex x y
  letI := FMap_kanComplex x.1 y.1
  exact (realVertexMapPi_bijective_iff (incl x y) v (n+1)).2 (coreFMapComponent_mapπ_bijective x y v n)

end StableAdams.PLocalStableAdamsConjecture.CoreMappingComponents
