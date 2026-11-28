module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluationNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Counit, loop comparison and realized Kan loop evaluation

Pointed forms of the counit `ε_W : |Sing W| → W`, its triangle identities and naturality, and the
exact identity

`Ω ε_W ∘ e_{Sing W} ∘ |ν_W| = ε_{Ω W} : |Sing Ω W| → Ω W`

relating the loop comparison `ν_W : Sing Ω W ≅ Ωₛ Sing W`, the realized Kan loop evaluation
`e_K : |Ωₛ K| → Ω |K|` and the counits (`counit_loop_identity`). It is proved through the
adjunction: both sides have adjoint the identity of `Sing Ω W`, by the unit/counit factorization
`η ≫ Sing e ≫ ν = Ωₛ η` of `e` and the triangle identity.
-/

open CategoryTheory Limits Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

open RealizationPiZero PtSSet PtTop Spectrum KanCx SingularCube LoopComparison

lemma ptSSet_hom_ext {K L : PtSSet.{u}} {f g : K ⟶ L} (h : toSSet.map f = toSSet.map g) :
    f = g := by
  refine NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h k) x

/-- The pointed counit `(|Sing W|, *) → W`. -/
noncomputable def epsP (W : PtTop.{u}) : rp (sing W) ⟶ W where
  f := (sSetTopAdj.counit.app W.X).hom
  map_pt := by
    have h : (TopCat.toSSet.map (sSetTopAdj.counit.app W.X)).app _
        ((sSetTopAdj.unit.app (TopCat.toSSet.obj W.X)).app _ (y0 W.pt)) = y0 W.pt :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (sSetTopAdj.right_triangle_components W.X) _) _
    have h0 : (sSetTopAdj.unit.app (TopCat.toSSet.obj W.X)).app _ (y0 W.pt) =
        y0 (T := (rp (sing W)).X) (rp (sing W)).pt := unit_pt0 (sing W)
    rw [h0] at h
    exact TopCat.toSSetObj₀Equiv.symm.injective h

/-- The pointed unit `K → Sing |K|` in pointed form. -/
lemma toSSet_map_uK' (K : PtSSet.{u}) : toSSet.map (uK K) = unitT K := rfl

/-- **First triangle identity**: `ε_{|K|} ∘ |η_K| = id`. -/
lemma rmap_uK_epsP (K : PtSSet.{u}) : rmap (uK K) ≫ epsP (rp K) = 𝟙 (rp K) := by
  apply PtTop.hom_ext
  have h := sSetTopAdj.left_triangle_components (toSSet.obj K)
  exact congrArg TopCat.Hom.hom h

/-- **Second triangle identity**: `Sing ε_W ∘ η_{Sing W} = id`. -/
lemma uK_singMap_epsP (W : PtTop.{u}) : uK (sing W) ≫ singMap (epsP W) = 𝟙 (sing W) := by
  apply ptSSet_hom_ext
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  exact sSetTopAdj.right_triangle_components W.X

/-- **Naturality of the counit**: `ε_{W'} ∘ |Sing g| = g ∘ ε_W`. -/
lemma rmap_singMap_epsP {W W' : PtTop.{u}} (g : W ⟶ W') :
    rmap (singMap g) ≫ epsP W' = epsP W ≫ g := by
  apply PtTop.hom_ext
  exact congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality (TopCat.ofHom g.f))

/-- **Naturality of the pointed unit**. -/
lemma uK_naturality {K L : PtSSet.{u}} (f : K ⟶ L) : f ≫ uK L = uK K ≫ singMap (rmap f) := by
  apply ptSSet_hom_ext
  rw [Functor.map_comp, Functor.map_comp]
  exact unitT_naturality f

/-- Maps out of a realization are determined by their adjoints. -/
lemma ptTop_ext_of_adj {K : PtSSet.{u}} {W : PtTop.{u}} {f g : rp K ⟶ W}
    (h : uK K ≫ singMap f = uK K ≫ singMap g) : f = g := by
  apply PtTop.hom_ext
  have h' := congrArg toSSet.map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  have e : (sSetTopAdj.homEquiv _ _) (TopCat.ofHom f.f) = (sSetTopAdj.homEquiv _ _)
      (TopCat.ofHom g.f) := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact h'
  exact congrArg TopCat.Hom.hom ((sSetTopAdj.homEquiv _ _).injective e)

/-! ### The realized Kan loop evaluation as a pointed map -/

/-- `e_K : (|Ωₛ K|, *) → Ω (|K|, *)`. -/
noncomputable def ev (K : PtSSet.{u}) : rp (PtSSet.loop K) ⟶ PtTop.loop (rp K) :=
  TwoSidedNerveBarComparison.kanLoopEvalHom K

lemma ev_f (K : PtSSet.{u}) : (ev K).f = TwoSidedNerveBarComparison.kanLoopEval K := rfl

/-- **Naturality of `e`** in pointed maps. -/
lemma ev_natural {K K' : PtSSet.{u}} (f : K ⟶ K') :
    rmap (PtSSet.mapObjMap (A := ptCircle) f) ≫ ev K' = ev K ≫ PtTop.loopMap (rmap f) := by
  apply PtTop.hom_ext
  ext z : 1
  apply Path.ext
  funext τ
  exact ReducedSuspensionCWStructure.kanLoopEval_natural f z τ

lemma uK_loop_ev (K : PtSSet.{u}) :
    uK (PtSSet.loop K) ≫ singMap (ev K) ≫ nu (rp K) = PtSSet.mapObjMap (uK K) :=
  TwoSidedNerveBarComparison.kanLoopEval_adjoint_factorization K

/-- **The counit–loop identity** `Ω ε_W ∘ e_{Sing W} ∘ |ν_W| = ε_{Ω W}`. -/
theorem counit_loop_identity (W : PtTop.{u}) :
    rmap (nu W) ≫ ev (sing W) ≫ PtTop.loopMap (epsP W) = epsP (PtTop.loop W) := by
  apply ptTop_ext_of_adj
  rw [uK_singMap_epsP]
  let X := uK (PtSSet.loop (sing W)) ≫ singMap (ev (sing W)) ≫ singMap (PtTop.loopMap (epsP W))
  have hc : PtSSet.mapObjMap (A := ptCircle) (uK (sing W)) ≫
      PtSSet.mapObjMap (A := ptCircle) (singMap (epsP W)) = 𝟙 _ :=
    ((PtSSet.mapFunctor ptCircle).map_comp _ _).symm.trans
      ((congrArg (PtSSet.mapFunctor ptCircle).map (uK_singMap_epsP W)).trans
        ((PtSSet.mapFunctor ptCircle).map_id _))
  have hX : X ≫ nu W = 𝟙 _ := by
    have n1 := nu_naturality (epsP W)
    change (uK _ ≫ singMap (ev (sing W)) ≫ singMap (PtTop.loopMap (epsP W))) ≫ nu W = _
    rw [Category.assoc, Category.assoc, n1, ← Category.assoc (singMap (ev (sing W))),
      ← Category.assoc, uK_loop_ev]
    exact hc
  have hX' : X = inv (nu W) := by
    rw [← Category.comp_id X, ← IsIso.hom_inv_id (nu W), ← Category.assoc, hX,
      Category.id_comp]
  have hu := uK_naturality (nu W)
  calc uK (sing (PtTop.loop W)) ≫ singMap (rmap (nu W) ≫ ev (sing W) ≫ PtTop.loopMap (epsP W))
      = (uK (sing (PtTop.loop W)) ≫ singMap (rmap (nu W))) ≫ singMap (ev (sing W)) ≫
          singMap (PtTop.loopMap (epsP W)) := by
        simp only [Category.assoc]
        rfl
    _ = (nu W ≫ uK (PtSSet.loop (sing W))) ≫ singMap (ev (sing W)) ≫
          singMap (PtTop.loopMap (epsP W)) := by rw [hu]
    _ = nu W ≫ X := by simp only [Category.assoc]; rfl
    _ = 𝟙 _ := by rw [hX', IsIso.hom_inv_id]

end StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
