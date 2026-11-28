module

public import Mathlib.CategoryTheory.SmallObject.Basic
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Adjunction
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.Boundary
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.FreeDiagramAdjunction
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free cells of comma rectification: consequences for saturated classes

Projective boundary cells `F_b ∂Δ[k] → F_b Δ[k]` and projective left-horn cells `F_b Λ^i[n] → F_b Δ[n]`
(`i < n`) permit the small object argument in `Fun(B, sSet)` (their sources are finitely presentable). Each
boundary (resp. left horn) inclusion over `N B` is sent by `L_B` to a pushout of a single projective boundary
(resp. horn) cell, so `L_B`, being left adjoint to `R_B`, sends the weakly saturated class of boundary
inclusions over `N B` — which contains every monomorphism — into the weakly saturated class of projective
boundary cells, and the weakly saturated class of left horns into the retracts of projective horn-cell
complexes.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet

variable {B : Type u} [SmallCategory B]

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-! ### Projective cells -/

/-- **Projective boundary cells** `F_b ∂Δ[k] → F_b Δ[k]`. -/
def Ibd : MorphismProperty (B ⥤ SSet.{u}) :=
  ofHoms (fun x : B × ℕ => FbMap x.1 (∂Δ[x.2] : (Δ[x.2] : SSet.{u}).Subcomplex).ι)

/-- The index of a left horn `Λ^i[n] ⊂ Δ[n]`, `i < n`. -/
abbrev LHIdx := Σ n : ℕ, {i : Fin (n + 1) // i ≠ Fin.last n}

instance : IsSmall.{u} (Ibd (B := B)) := by
  unfold Ibd
  infer_instance

instance : IsCardinalForSmallObjectArgument (Ibd (B := B)) Cardinal.aleph0.{u} where
  preservesColimit {A B' X Y} i hi f hf := by
    obtain ⟨x⟩ := hi
    infer_instance

instance : HasSmallObjectArgument.{u} (Ibd (B := B)) where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-! ### Boundary and horn inclusions over `N B` -/

/-- The inclusion `K ⊆ Δ[n]` over a simplex `σ`. -/
def overIncl {n : ℕ} (K : (Δ[n] : SSet.{u}).Subcomplex) (σ : (Δ[n] : SSet.{u}) ⟶ nerve B) :
    Over.mk (K.ι ≫ σ) ⟶ Over.mk σ :=
  Over.homMk K.ι rfl

/-- **Boundary inclusions over `N B`** (over every simplex, degenerate ones included). -/
def BdO : MorphismProperty (Over (nerve B)) :=
  ofHoms (fun x : Σ n : ℕ, ((Δ[n] : SSet.{u}) ⟶ nerve B) => overIncl (∂Δ[x.1] : (Δ[x.1] : SSet.{u}).Subcomplex) x.2)

lemma exists_sg {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ nerve B) : ∃ c : ComposableArrows B n, σ = sg c :=
  ⟨SSet.yonedaEquiv σ, (Equiv.symm_apply_apply _ _).symm⟩

/-- **`L_B` of a boundary inclusion is a pushout of one projective boundary cell.** -/
lemma Lfun_BdO {X Y : Over (nerve B)} (g : X ⟶ Y) (hg : BdO g) : (Ibd (B := B)).pushouts (Lfun.map g) := by
  obtain ⟨⟨n, σ⟩⟩ := hg
  obtain ⟨c, rfl⟩ := exists_sg σ
  exact pushouts_mk _ (boundary_isPushout c) (ofHoms.mk (c.obj (Fin.last n), n))

/-! ### Transfer of weakly saturated classes along `L_B ⊣ R_B` -/

/-- A left adjoint sends `P.rlp.llp` into `Q.rlp.llp` when it sends `P` there. -/
lemma Lfun_llp_rlp (P : MorphismProperty (Over (nerve B))) (Q : MorphismProperty (B ⥤ SSet.{u}))
    (hPQ : ∀ {X Y : Over (nerve B)} (g : X ⟶ Y), P g → Q.rlp.llp (Lfun.map g)) {X Y : Over (nerve B)} (g : X ⟶ Y)
    (hg : P.rlp.llp g) : Q.rlp.llp (Lfun.map g) := by
  intro E E' q hq
  rw [adj.hasLiftingProperty_iff]
  apply hg
  intro A A' p hp
  rw [← adj.hasLiftingProperty_iff]
  exact hPQ p hp q hq

lemma pushouts_le_llp_rlp (Q : MorphismProperty (B ⥤ SSet.{u})) : Q.pushouts ≤ Q.rlp.llp :=
  (pushouts_monotone (le_llp_rlp Q)).trans pushouts_le

/-! ### Monomorphisms over `N B` -/

/-- Lifting in `Over (N B)` from lifting of the underlying maps. -/
lemma over_hasLift {A A' E E' : Over (nerve B)} (i : A ⟶ A') (q : E ⟶ E') [HasLiftingProperty i.left q.left] :
    HasLiftingProperty i q := by
  constructor
  intro t b sq
  have sq' : CommSq t.left i.left q.left b.left := ⟨by rw [← Over.comp_left, sq.w, Over.comp_left]⟩
  have hw : sq'.lift ≫ E.hom = A'.hom := by
    rw [← Over.w q, ← Category.assoc, sq'.fac_right, Over.w b]
  let L : A' ⟶ E := Over.homMk sq'.lift hw
  refine ⟨⟨{ l := L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · exact Over.OverMorphism.ext sq'.fac_left
  · exact Over.OverMorphism.ext sq'.fac_right

/-- **Every monomorphism over `N B` is in the weakly saturated class of boundary inclusions.** -/
lemma mono_le_BdO {A A' : Over (nerve B)} (i : A ⟶ A') [Mono i.left] : (BdO (B := B)).rlp.llp i := by
  intro E E' q hq
  have hql : (monomorphisms SSet.{u}).rlp q.left := by
    rw [KQ.rlp_mono_iff]
    intro K K' j hj
    obtain ⟨n⟩ := hj
    constructor
    intro t b sq
    let σ : (Δ[n] : SSet.{u}) ⟶ nerve B := b ≫ E'.hom
    have w : (overIncl (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) σ).left ≫ b = (∂Δ[n]).ι ≫ b := rfl
    let t' : Over.mk ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ σ) ⟶ E :=
      Over.homMk t (by
        change t ≫ E.hom = _ ≫ b ≫ E'.hom
        rw [← Over.w q, ← Category.assoc, sq.w, Category.assoc])
    let b' : Over.mk σ ⟶ E' := Over.homMk b rfl
    have sqo : CommSq t' (overIncl (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) σ) q b' :=
      ⟨Over.OverMorphism.ext sq.w⟩
    have := hq _ (ofHoms.mk (⟨n, σ⟩ : Σ n : ℕ, ((Δ[n] : SSet.{u}) ⟶ nerve B)))
    have h1 : (overIncl (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) σ).left ≫ sqo.lift.left = t :=
      congrArg CommaMorphism.left sqo.fac_left
    have h2 : sqo.lift.left ≫ q.left = b := congrArg CommaMorphism.left sqo.fac_right
    exact ⟨⟨{ l := sqo.lift.left, fac_left := h1, fac_right := h2 }⟩⟩
  have := hql i.left (monomorphisms.infer_property _)
  exact over_hasLift i q

end CommaRect

end StableAdams.SectionedFibrationClassification
