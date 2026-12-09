module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.TagContraction
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lift families of operator/time-string maps

The supplied operator/time-string maps `(∏_s ∏_j E(|α_s⁻¹ j|)) × X(a₀) × Δ[r] → V`, one for every
composable string `α₁, …, α_r`, are exactly a family of simplicial maps
`L r : col_r(bar X) ⊗ Δ[r] ⟶ V` out of the `r`-th column of the bar (a degree-`m` simplex of `col_r`
is a length-`r` string of degree-`m` elements: the initial value and the operation parameters),
lying over the base string (`LiftFamily.base`). The **string identities** — time faces and
degeneracies replaced by substituted operators, identities and the initial action — are the single
equation `LiftFamily.strId`: every simplex `(e, β)` is evaluated by its own restricted string,
`L r (e, β) = L m (β^* e, id)`. Time edges are `p`-coCartesian (`LiftFamily.coCart`).

`lastPB_snd`: the last-fibre inclusion `lastPB` followed by the second projection of the pullback
over a base simplex is constant at the last vertex.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

open StableAdams.GammaSpaceHomotopyTheory

variable {B : Type u} [Category.{u} B] {D : DegCat B} (X : DMod D)

/-- The `r`-th column of the bar: `m ↦` length-`r` strings of degree-`m` elements. -/
abbrev col (r : ℕ) : SSet.{u} := ((flipFunctor _ _ _).obj (bar X)).obj (op ⦋r⦌)

variable {X}

/-- The base string of an element string. -/
abbrev tagStr {m r : ℕ} (e : ComposableArrows (El X m) r) : ComposableArrows B r := e ⋙ elTag X m

/-- The restriction of a string along a time simplex `β`. -/
abbrev restrS {m r : ℕ} (e : ComposableArrows (El X m) r) (β : ⦋m⦌ ⟶ ⦋r⦌) : ComposableArrows (El X m) m :=
  (SimplexCategory.toCat.map β).toFunctor ⋙ e

/-- The identity time simplex. -/
abbrev idS (U : SimplexCategoryᵒᵖ) : (Δ[U.unop.len] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm (𝟙 _)

variable (X)

/-- **The supplied operator/time-string maps** into `p : V → N B`, with their exact string identities. -/
structure LiftFamily {V : SSet.{u}} (p : V ⟶ nerve B) where
  /-- the length-`r` string maps -/
  L : ∀ r : ℕ, col X r ⊗ Δ[r] ⟶ V
  /-- they lie over the base strings -/
  base : ∀ (r : ℕ) (U : SimplexCategoryᵒᵖ) (e : (col X r).obj U) (β : (Δ[r] : SSet.{u}).obj U),
    p.app U ((L r).app U (e, β)) =
      (nerve B).map (SSet.stdSimplex.objEquiv β).op (tagStr (e : ComposableArrows (El X U.unop.len) r))
  /-- **the string identities**: every simplex is evaluated by its own restricted string -/
  strId : ∀ (r : ℕ) (U : SimplexCategoryᵒᵖ) (e : (col X r).obj U) (β : (Δ[r] : SSet.{u}).obj U),
    (L r).app U (e, β) = (L U.unop.len).app U
      ((restrS (e : ComposableArrows (El X U.unop.len) r) (SSet.stdSimplex.objEquiv β) : (col X _).obj U), idS U)
  /-- time edges are coCartesian -/
  coCart : ∀ e : (col X 1) _⦋0⦌, PrefixSlice.IsCoCartesian p (lift (SSet.const e) (𝟙 Δ[1]) ≫ L 1)

variable {X} {V : SSet.{u}} {p : V ⟶ nerve B} (F : LiftFamily X p)

/-- The vertex of `N B` at `b`. -/
abbrev vtxB (b : B) : (nerve B) _⦋0⦌ := ComposableArrows.mk₀ b

/-! ### The last-fibre square -/

lemma lastPB_snd {r : ℕ} (σ : ComposableArrows B r) :
    lastPB X σ ≫ pullback.snd (tproj X) (τHat σ) = SSet.const (KanFib.vtx (Fin.last r)) := by
  rw [lastPB, Category.assoc, pIso_hom_snd]
  rfl

end StableAdams.SectionedFibrationClassification.OpRec
