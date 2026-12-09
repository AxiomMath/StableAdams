module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FundamentalGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison with the fundamental groupoid of the geometric realization

For a topological space `T`, an edge of the singular simplicial set `Sing T` is a path in `T`, and
a `2`-simplex gives a homotopy between the composite of two of its edges and the third, because
the topological `2`-simplex is convex and hence simply connected. This gives a functor
`singHo T : ho (Sing T) ⥤ Π T` to the topological fundamental groupoid (`singHo`).

For a simplicial set `K`, composing with the unit `K ⟶ Sing |K|` and extending to the free
groupoid gives the **realization comparison**
`realizationFunctor K : Π₁ K ⥤ Π |K|`
from the combinatorial fundamental groupoid `FreeGroupoid (ho K)` to the fundamental groupoid of
the geometric realization.

This file only constructs the natural comparison map. That it is an equivalence is proved in
`StableAdams/AlgebraicTopology/SimplicialSet/FundamentalGroupoid/SingularComplex.lean`
(`isEquivalence_realizationFunctor`). That proof uses `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit`
and the singular prism and horn-filler lemmas.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite TopCat SSet Convexity
open SimplexCategory.Truncated SimplicialObject.Truncated

namespace StableAdams.EtaleHomotopyType

namespace Realization

variable {T : TopCat.{u}}

/-- The continuous map of a singular `n`-simplex. -/
abbrev sing {n : ℕ} (x : (toSSet.obj T) _⦋n⦌) : C(StdSimplex ℝ (Fin (n + 1)), T) :=
  T.toSSetObjEquiv _ x

/-- The point of a singular vertex. -/
abbrev pt (x : (toSSet.obj T) _⦋0⦌) : T := toSSetObj₀Equiv x

/-- The parametrization of the topological `1`-simplex by the unit interval. -/
abbrev φ : unitInterval → StdSimplex ℝ (Fin 2) := StdSimplex.homeomorphI.symm

lemma φ_zero : φ 0 = StdSimplex.single 0 :=
  StdSimplex.homeomorphI_symm_zero

lemma φ_one : φ 1 = StdSimplex.single 1 :=
  StdSimplex.homeomorphI_symm_one

lemma sing_zero (x : (toSSet.obj T) _⦋0⦌) (z : StdSimplex ℝ (Fin 1)) : sing x z = pt x := by
  rw [pt, toSSetObj₀Equiv_apply]
  exact congrArg _ (Subsingleton.elim _ _)

lemma pt_δ (e : (toSSet.obj T) _⦋1⦌) (i : Fin 2) :
    pt ((toSSet.obj T).δ i e) = sing e (StdSimplex.single (i.succAbove 0)) := by
  rw [← sing_zero _ (StdSimplex.single 0), toSSetObjEquiv_δ_apply, StdSimplex.map_single]

/-- The path of a singular `1`-simplex. -/
def edgeFun (e : (toSSet.obj T) _⦋1⦌) : C(unitInterval, T) :=
  (sing e).comp ⟨φ, StdSimplex.homeomorphI.symm.continuous⟩

variable (T) in
/-- The `2`-truncated singular simplicial set. -/
abbrev V2 : SSet.Truncated.{u} 2 := (SSet.truncation 2).obj (toSSet.obj T)

/-- A truncated vertex, as a vertex. -/
abbrev U0 (x : (V2 T) _⦋0⦌₂) : (toSSet.obj T) _⦋0⦌ := x
/-- A truncated edge, as an edge. -/
abbrev U1 (x : (V2 T) _⦋1⦌₂) : (toSSet.obj T) _⦋1⦌ := x
/-- A truncated `2`-simplex, as a `2`-simplex. -/
abbrev U2 (x : (V2 T) _⦋2⦌₂) : (toSSet.obj T) _⦋2⦌ := x

lemma pt_src {x y : (V2 T) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) :
    pt (U0 x) = sing (U1 e.edge) (StdSimplex.single 0) := by
  have h : (toSSet.obj T).δ 1 (U1 e.edge) = U0 x := e.src_eq
  exact (congrArg pt h).symm.trans (pt_δ _ 1)

lemma pt_tgt {x y : (V2 T) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) :
    pt (U0 y) = sing (U1 e.edge) (StdSimplex.single 1) := by
  have h : (toSSet.obj T).δ 0 (U1 e.edge) = U0 y := e.tgt_eq
  exact (congrArg pt h).symm.trans (pt_δ _ 0)

lemma sing_δ_vertex (τ : (toSSet.obj T) _⦋2⦌) (i : Fin 3) (j : Fin 2) :
    sing ((toSSet.obj T).δ i τ) (StdSimplex.single j) = sing τ (StdSimplex.single (i.succAbove j)) :=
  (toSSetObjEquiv_δ_apply τ i _).trans (congrArg _ (StdSimplex.map_single _ _))

/-- The path of an edge of the singular simplicial set. -/
def edgePath {x y : (V2 T) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) : Path (pt (U0 x)) (pt (U0 y)) where
  toFun := edgeFun (U1 e.edge)
  continuous_toFun := (edgeFun (U1 e.edge)).continuous
  source' := by
    change sing (U1 e.edge) (φ 0) = pt (U0 x)
    rw [φ_zero]
    exact (pt_src e).symm
  target' := by
    change sing (U1 e.edge) (φ 1) = pt (U0 y)
    rw [φ_one]
    exact (pt_tgt e).symm

lemma edgePath_coe {x y : (V2 T) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) :
    ⇑(edgePath e) = edgeFun (U1 e.edge) := rfl

/-- The face path `t ↦ StdSimplex.map i.succAbove (φ t)` in the topological `2`-simplex. -/
def facePath (i : Fin 3) {a b : Fin 3} (ha : i.succAbove 0 = a) (hb : i.succAbove 1 = b) :
    Path (StdSimplex.single (R := ℝ) a) (StdSimplex.single b) where
  toFun t := StdSimplex.map i.succAbove (φ t)
  continuous_toFun := (StdSimplex.continuous_map ℝ _).comp StdSimplex.homeomorphI.symm.continuous
  source' := by
    change StdSimplex.map i.succAbove (φ 0) = _
    rw [φ_zero, StdSimplex.map_single, ha]
  target' := by
    change StdSimplex.map i.succAbove (φ 1) = _
    rw [φ_one, StdSimplex.map_single, hb]

lemma edgeFun_δ (τ : (toSSet.obj T) _⦋2⦌) (i : Fin 3) (t : unitInterval) :
    edgeFun ((toSSet.obj T).δ i τ) t = sing τ (StdSimplex.map i.succAbove (φ t)) :=
  toSSetObjEquiv_δ_apply τ i (φ t)

/-- A homotopy of composites of paths survives casting the endpoints. -/
lemma homotopic_cast {X : Type*} [TopologicalSpace X] {a b c a' b' c' : X} (A : Path a b)
    (B : Path b c) (C : Path a c) (H : (A.trans B).Homotopic C) (ha : a' = a) (hb : b' = b)
    (hc : c' = c) : ((A.cast ha hb).trans (B.cast hb hc)).Homotopic (C.cast ha hc) := by
  subst ha hb hc
  exact H

instance : SimplyConnectedSpace (StdSimplex ℝ (Fin 3)) := by
  have : ContractibleSpace (StdSimplex ℝ (Fin 3)) := inferInstance
  infer_instance

lemma singHo_map_id (x : (V2 T) _⦋0⦌₂) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (edgePath (SSet.Truncated.Edge.id x))) =
      𝟙 _ := by
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk (Path.refl _)
  congr 1
  ext t
  change sing ((toSSet.obj T).σ 0 (U0 x)) (φ t) = pt (U0 x)
  exact (toSSetObjEquiv_σ_apply (U0 x) 0 (φ t)).trans (sing_zero _ _)

lemma singHo_map_comp {x₀ x₁ x₂ : (V2 T) _⦋0⦌₂} {e₀₁ : SSet.Truncated.Edge x₀ x₁}
    {e₁₂ : SSet.Truncated.Edge x₁ x₂} {e₀₂ : SSet.Truncated.Edge x₀ x₂}
    (h : SSet.Truncated.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (edgePath e₀₁)) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (edgePath e₁₂)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (edgePath e₀₂)) := by
  let τ : (toSSet.obj T) _⦋2⦌ := U2 h.simplex
  have h₂ : (toSSet.obj T).δ 2 τ = U1 e₀₁.edge := h.d₂
  have h₀ : (toSSet.obj T).δ 0 τ = U1 e₁₂.edge := h.d₀
  have h₁ : (toSSet.obj T).δ 1 τ = U1 e₀₂.edge := h.d₁
  let q₂ := facePath 2 (a := 0) (b := 1) rfl rfl
  let q₀ := facePath 0 (a := 1) (b := 2) rfl rfl
  let q₁ := facePath 1 (a := 0) (b := 2) rfl rfl
  have hτ : ∀ (i : Fin 3) {a b : Fin 3} (ha : i.succAbove 0 = a) (hb : i.succAbove 1 = b)
      {y z : (V2 T) _⦋0⦌₂} (e : SSet.Truncated.Edge y z)
      (he : (toSSet.obj T).δ i τ = U1 e.edge) (hy : pt (U0 y) = sing τ (StdSimplex.single a))
      (hz : pt (U0 z) = sing τ (StdSimplex.single b)),
      edgePath e = ((facePath i ha hb).map (sing τ).continuous).cast hy hz := by
    intro i a b ha hb y z e he hy hz
    ext t
    change edgeFun (U1 e.edge) t = sing τ (StdSimplex.map i.succAbove (φ t))
    rw [← he, edgeFun_δ]
  have p0 : pt (U0 x₀) = sing τ (StdSimplex.single 0) :=
    (pt_src e₀₁).trans ((congrArg (fun z => sing z (StdSimplex.single 0)) h₂.symm).trans
      (sing_δ_vertex τ 2 0))
  have p1 : pt (U0 x₁) = sing τ (StdSimplex.single 1) :=
    (pt_tgt e₀₁).trans ((congrArg (fun z => sing z (StdSimplex.single 1)) h₂.symm).trans
      (sing_δ_vertex τ 2 1))
  have p2 : pt (U0 x₂) = sing τ (StdSimplex.single 2) :=
    (pt_tgt e₁₂).trans ((congrArg (fun z => sing z (StdSimplex.single 1)) h₀.symm).trans
      (sing_δ_vertex τ 0 1))
  change Path.Homotopic.Quotient.mk ((edgePath e₀₁).trans (edgePath e₁₂)) =
    Path.Homotopic.Quotient.mk (edgePath e₀₂)
  rw [hτ 2 rfl rfl e₀₁ h₂ p0 p1, hτ 0 rfl rfl e₁₂ h₀ p1 p2, hτ 1 rfl rfl e₀₂ h₁ p0 p2]
  refine Quotient.sound (homotopic_cast _ _ _ ?_ p0 p1 p2)
  have H := (SimplyConnectedSpace.paths_homotopic (q₂.trans q₀) q₁).map (sing τ)
  rw [Path.map_trans] at H
  exact H

variable (T) in
/-- **The singular realization functor** `ho (Sing T) ⥤ Π T`: vertices are points, edges are
paths, and `2`-simplices give the composition homotopies. -/
def singHo : (V2 T).HomotopyCategory ⥤ FundamentalGroupoid T :=
  SSet.Truncated.HomotopyCategory.lift (fun x => FundamentalGroupoid.mk (pt (U0 x)))
    (fun e => FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (edgePath e)))
    singHo_map_id singHo_map_comp

@[simp]
lemma singHo_obj_mk (x : (V2 T) _⦋0⦌₂) :
    (singHo T).obj (SSet.Truncated.HomotopyCategory.mk x) = ⟨pt (U0 x)⟩ := rfl

lemma singHo_map_homMk {x y : (V2 T) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) :
    (singHo T).map (SSet.Truncated.HomotopyCategory.homMk e) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (edgePath e)) :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk _ _ singHo_map_id singHo_map_comp e

/-- **The realization comparison** `Π₁ K ⥤ Π |K|`, from the combinatorial fundamental groupoid
`FreeGroupoid (ho K)` to the fundamental groupoid of the geometric realization. On `ho K` it is
`ho (η_K)` followed by `singHo |K|`, where `η_K : K ⟶ Sing |K|` is the unit. -/
def realizationFunctor (K : SSet.{u}) :
    FreeGroupoid K.HomotopyCategory ⥤ FundamentalGroupoid (SSet.toTop.obj K) :=
  FreeGroupoid.lift (SSet.mapHomotopyCategory (sSetTopAdj.unit.app K) ⋙ singHo (SSet.toTop.obj K))

/-- The point of `|K|` of a vertex `k` of `K`. -/
abbrev realPt {K : SSet.{u}} (k : K _⦋0⦌) : SSet.toTop.obj K :=
  pt ((sSetTopAdj.unit.app K).app _ k)

lemma realizationFunctor_obj {K : SSet.{u}} (k : K _⦋0⦌) :
    (realizationFunctor K).obj (OneDescent.fgObj K k) = FundamentalGroupoid.mk (realPt k) := rfl

lemma fundamentalGroupoid_map_eq {K L : SSet.{u}} (f : K ⟶ L) :
    (OneDescent.fundamentalGroupoid.map f : FreeGroupoid K.HomotopyCategory ⥤
      FreeGroupoid L.HomotopyCategory) = FreeGroupoid.map (SSet.mapHomotopyCategory f) := rfl

end Realization

end StableAdams.EtaleHomotopyType
