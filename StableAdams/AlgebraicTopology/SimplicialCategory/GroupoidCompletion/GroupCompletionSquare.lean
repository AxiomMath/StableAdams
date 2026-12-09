module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FiberwiseCriterion
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.BarConstructionRows
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.HomotopyCartesianDescent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The group-completion square of a simplicial category whose `π₀` is a groupoid

For a simplicial category `C` (`Category.{u}`, `SSet.{u}`-enriched) all of whose degree-`0`
arrows are invertible in `π₀ C` (`Pi0Gpd C`), and objects `x y`:

* **`outerHC_projB`**: every outer operator square of `N(C_• ↓ y) → N(C_•)` is homotopy
  cartesian (fibres `C(b_k, y)`, fibre maps pre-composition with a vertex, weak by
  `InvertibleVertexTranslation.preV_weak`);
* **`hc_chi`**: the square
  `C(x, y) → diag N(C_• ↓ y)` over `Δ[0] → diag N(C_•)` (the point `x`)
  is homotopy cartesian (`vertex_hc`, sharp fibres of the degree-`0` row);
* **`wcontr_diag_overB`**: `diag N(C_• ↓ y)` is weakly contractible (inner levelwise: `C_q ↓ y`
  has a terminal object).

This is the simplicial form of "`C(x, y) ≃ Ω_{x,y} B C`" for `π₀ C` a groupoid (Dwyer–Kan §9.3,
the group completion step), proved with the Bousfield–Friedlander/Rezk sharp descent; no fixed-degree comparison is involved.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

attribute [local instance] KanQuillen.modelCategory

variable (C : Type u) [Category.{u} C] [SimplicialCategory C]

/-- **`π₀ C` is a groupoid**: every degree-`0` arrow is invertible in `π₀ C`. -/
def Pi0Gpd : Prop :=
  ∀ (a b : C) (f : (EnrichedCategory.Hom (V := SSet.{u}) a b) _⦋0⦌),
    IsIso (mk0 f : (toPi0 a : Pi0 C) ⟶ toPi0 b)

variable {C}

/-- **Every outer square of `N(C_• ↓ y) → N(C_•)` is homotopy cartesian.** -/
theorem outerHC_projB (hC : Pi0Gpd C) (y : C) ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q') :
    MappingComplexComponents.OuterHC (projB C y) θ := by
  obtain ⟨⟨k⟩⟩ := q
  obtain ⟨⟨k'⟩⟩ := q'
  have hθ : θ = θ.unop.op := rfl
  refine hc_of_fibres _ _ _ _ _
    (fun b => EnrichedCategory.Hom (V := SSet.{u}) (unDeg (C := C)
      ((b : ComposableArrows (Deg C 0) k).obj (Fin.last k))) y)
    (fun b => inclB y (b : ComposableArrows (Deg C 0) k)) (fun b => (isPullback_inclB y b).w.symm)
    (fun b => SignedWordHammockDiagram.Sharp.isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_inclB y b)
      (isSharp_projB y k))
    (fun b => EnrichedCategory.Hom (V := SSet.{u}) (unDeg (C := C)
      ((b : ComposableArrows (Deg C 0) k').obj (Fin.last k'))) y)
    (fun b => inclB y (b : ComposableArrows (Deg C 0) k'))
    (fun b => (isPullback_inclB y b).w.symm)
    (fun b => SignedWordHammockDiagram.Sharp.isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_inclB y b)
      (isSharp_projB y k'))
    (fun b => InvertibleVertexTranslation.preV y (lastArr b θ.unop)) (fun b => inclB_outer y b θ.unop)
    (fun b => InvertibleVertexTranslation.preV_weak y _ (hC _ _ _))

variable (y : C)

/-- The vertex `x` of `N_0(C_0)`. -/
abbrev pt0 (x : C) : ComposableArrows (Deg C 0) 0 := ComposableArrows.mk₀ (toDeg 0 x)

/-- **`χ_x : C(x, y) → diag N(C_• ↓ y)`**, `f ↦ (x, f)`. -/
def chi (x : C) : EnrichedCategory.Hom (V := SSet.{u}) x y ⟶ diag.obj (overB C y) :=
  inclB y (pt0 x) ≫ ConstantPositiveRunCompletion.vertexChart (overB C y) 0 0

/-- The point `x` of `diag N(C_•)`. -/
def basePt (x : C) : (Δ[0] : SSet.{u}) ⟶ diag.obj (nerveB C) :=
  SSet.const (vtxB (pt0 x)) ≫ ConstantPositiveRunCompletion.vertexChart (nerveB C) 0 0

lemma chi_w (x : C) : pt _ ≫ basePt x = chi y x ≫ diag.map (projB C y) := by
  have h := (isPullback_inclB y (pt0 x)).w
  have h2 := ConstantPositiveRunCompletion.vertexChart_nat 0 0 (projB C y)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ConstantPositiveRunCompletion.vertexChart (nerveB C) 0 0) h.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (inclB y (pt0 x) ≫ ·) h2).trans
        (Category.assoc _ _ _).symm)))

/-- **The group-completion square** `C(x, y) → diag N(C_• ↓ y)` over the point `x` of
`diag N(C_•)` is homotopy cartesian when `π₀ C` is a groupoid. -/
theorem hc_chi (hC : Pi0Gpd C) (x : C) :
    IsHomotopyCartesian sSetFact (basePt x) (diag.map (projB C y)) (pt _) (chi y x)
      (chi_w y x) := by
  have hl := SignedWordHammockDiagram.Sharp.isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_inclB y (pt0 x))
    (isSharp_projB y 0)
  have hr := ConstantPositiveRunCompletion.vertex_hc (projB C y) (outerHC_projB hC y) 0 0
  exact PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ hl hr

lemma stdSimplex0_subsingleton (n : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
  ⟨fun a b => by
    obtain ⟨⟨m⟩⟩ := n
    exact SSet.yonedaEquiv.symm.injective (pt_ext _ _)⟩

/-- The terminal bisimplicial set. -/
abbrev termB : BisSet.{u} := (Functor.const _).obj (Δ[0] : SSet.{u})

lemma wcontr_diag_termB : SignedWordHammockDiagram.ThmA.WContr (diag.obj termB.{u}) := by
  have : IsIso (pt (diag.obj termB.{u})) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    have := stdSimplex0_subsingleton.{u} n
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj n) a b,
      fun z => ⟨z, Subsingleton.elim _ _⟩⟩
  exact SSetW.isWeakEquivalence_of_isIso _

/-- The map of `q ↦ N(C_q ↓ y)` to the point. -/
def toTermI : overI C y ⟶ (Functor.const _).obj (Δ[0] : SSet.{u}) where
  app _ := pt _
  naturality _ _ _ := pt_ext _ _

/-- **`diag N(C_• ↓ y)` is weakly contractible.** -/
theorem wcontr_diag_overB : SignedWordHammockDiagram.ThmA.WContr (diag.obj (overB C y)) := by
  have h1 : SSetW.IsWeakEquivalence (diag.map ((flipFunctor _ _ _).map (toTermI y))) :=
    Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun n =>
      SignedWordHammockDiagram.ThmA.toPoint_weak_of_terminal (Over.mkIdTerminal (X := toDeg n.unop.len y))
  have e : pt (diag.obj (overB C y)) =
      diag.map ((flipFunctor _ _ _).map (toTermI y)) ≫ pt (diag.obj termB.{u}) := pt_ext _ _
  unfold SignedWordHammockDiagram.ThmA.WContr
  rw [show SignedWordHammockDiagram.ThmA.toPt (diag.obj (overB C y)) = pt _ from rfl, e]
  exact h1.comp wcontr_diag_termB

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
