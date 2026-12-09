module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.Hom
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Enriched diagrams on the Barratt–Eccles operator category, universe-general

Universe-general version of the label-universe-dependent part of
`StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp`: `EDiagram` (enriched diagrams `𝒟 → sSet_*` with values in
`PtSSet.{u}`), reducedness, the `Π`-projection maps, specialness, and the restriction `ofGamma B`
of a Γ-space `B : GammaSpace.{u}` along `ξ`. The
operator category itself (`DHom`, `homSSet`, `piLift`, `zeroOp`) is reused,
since its operations are universe-free.
-/

open CategoryTheory Opposite Simplicial Equiv Limits

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp

open FinPt RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp

/-! ### Enriched diagrams -/

/-- An enriched diagram `𝒟 → sSet_*`: pointed simplicial sets `X(n)` with simplicial actions
`𝒟(m, n) × X(m) → X(n)` which are unital, associative and basepoint preserving. -/
structure EDiagram where
  /-- The values. -/
  obj : FinPt → PtSSet.{u}
  /-- The action in simplicial degree `q`. -/
  act : ∀ {m n : FinPt} (q : ℕ), DHom q m n → (obj m).obj (op ⦋q⦌) → (obj n).obj (op ⦋q⦌)
  act_natural : ∀ {m n : FinPt} {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (f : DHom q m n) (x : (obj m).obj (op ⦋q⦌)),
    act q' (f.map θ) (((obj m).map θ.op).toFun x) = ((obj n).map θ.op).toFun (act q f x)
  act_id : ∀ {m : FinPt} (q : ℕ) (x : (obj m).obj (op ⦋q⦌)), act q (DHom.id q m) x = x
  act_comp : ∀ {k m n : FinPt} (q : ℕ) (f : DHom q k m) (g : DHom q m n)
    (x : (obj k).obj (op ⦋q⦌)), act q (f.comp g) x = act q g (act q f x)
  act_point : ∀ {m n : FinPt} (q : ℕ) (f : DHom q m n), act q f ((obj m).obj (op ⦋q⦌)).point =
    ((obj n).obj (op ⦋q⦌)).point

namespace EDiagram

variable (D : EDiagram)

/-- A diagram is reduced when it sends `𝟎` to the point. -/
def IsReduced : Prop := ∀ q : ℕ, Subsingleton ((D.obj (FinPt.of 0)).obj (op ⦋q⦌))

end EDiagram

/-- The restriction of a Γ-space along `ξ : 𝒟 → ℱ`. -/
def ofGamma (B : GammaSpace.{u}) : EDiagram where
  obj := B.obj.obj
  act q f x := B.act f.α (op ⦋q⦌) x
  act_natural θ f x := B.act_naturality f.α θ.op x
  act_id q x := B.act_id (op ⦋q⦌) x
  act_comp q f g x := B.act_comp f.α g.α (op ⦋q⦌) x
  act_point q f := B.act_point f.α (op ⦋q⦌)

lemma isReduced_ofGamma (B : GammaSpace.{u}) : (ofGamma B).IsReduced := fun q => B.property _

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp
