module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightAnodyne
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Mathlib.Algebra.Order.Algebra
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The left cylinder (prism) filtration

Left anodyne maps — the left lifting class of left fibrations — are the saturation of the left horns
(retracts of transfinite compositions of pushouts of coproducts of `Λ^i[n] ↪ Δ[n]`, `n ≥ 1`,
`0 ≤ i < n`). A map is left anodyne exactly when its reversal is right anodyne. Reversal turns the
pushout-product of a monomorphism `A ↪ C` with `{0} ↪ Δ[1]` into the pushout-product of the reversed
monomorphism with `{1} ↪ Δ[1]`, which is right anodyne; hence
`(C × {0}) ∪ (A × Δ[1]) ↪ C × Δ[1]` is left anodyne, and every left fibration lifts it over any
prescribed base map with all of `A × Δ[1]` fixed.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet

/-- Left anodyne maps: the left lifting class of left fibrations. -/
def leftAnodyne : MorphismProperty SSet.{u} := leftFibrations.llp

lemma leftHornInclusions_eq_iSup : leftHornInclusions.{u} =
    ⨆ (n : ℕ), MorphismProperty.ofHoms (fun p : {p : Fin (n + 2) // p < Fin.last (n + 1)} ↦ Λ[n + 1, p.1].ι) := by
  ext X Y f
  simp only [MorphismProperty.iSup_iff]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨_, MorphismProperty.ofHoms.mk (⟨i, h⟩ : {p : Fin _ // p < Fin.last _})⟩
  · rintro ⟨n, ⟨p⟩⟩
    exact leftHornInclusions.intro p.1 p.2

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance : MorphismProperty.IsSmall.{u} leftHornInclusions.{u} := by
  rw [leftHornInclusions_eq_iSup]
  have (n : ℕ) : MorphismProperty.IsSmall.{u}
      (MorphismProperty.ofHoms.{u} fun p : {p : Fin (n + 2) // p < Fin.last (n + 1)} ↦ Λ[n + 1, p.1].ι) :=
    isSmall_ofHoms ..
  exact isSmall_iSup _

instance : IsCardinalForSmallObjectArgument leftHornInclusions.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [leftHornInclusions_eq_iSup, MorphismProperty.iSup_iff] at hi
      obtain ⟨n, ⟨i⟩⟩ := hi
      infer_instance
    infer_instance

instance : HasSmallObjectArgument.{u} leftHornInclusions.{u} where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-! ### Reversal -/

/-- **A map is left anodyne exactly when its reversal is right anodyne** (one direction). -/
lemma leftAnodyne_of_rightAnodyne_op {A B : SSet.{u}} (f : A ⟶ B) (h : rightAnodyne (opFunctor.map f)) :
    leftAnodyne f := by
  intro X Y q hq
  rw [← hasLiftingProperty_op_iff]
  exact h _ ((rightFibrations_op_iff q).2 hq)

section PushoutOp

variable {X₁ Y₁ X₂ Y₂ : SSet.{u}} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}

/-- The tensorator of reversal. -/
noncomputable abbrev μ (X Y : SSet.{u}) : opFunctor.obj X ⊗ opFunctor.obj Y ⟶ opFunctor.obj (X ⊗ Y) :=
  Functor.LaxMonoidal.μ opFunctor X Y

/-- **Reversal of a pushout-product.** -/
noncomputable def pushoutObjObjOp (sq : (curriedTensor SSet.{u}).PushoutObjObj f₁ f₂) :
    (curriedTensor SSet.{u}).PushoutObjObj (opFunctor.map f₁) (opFunctor.map f₂) where
  pt := opFunctor.obj sq.pt
  inl := μ _ _ ≫ opFunctor.map sq.inl
  inr := μ _ _ ≫ opFunctor.map sq.inr
  isPushout := (sq.isPushout.map opEquivalence.functor).of_iso (Functor.Monoidal.μIso opFunctor X₁ X₂).symm
    (Functor.Monoidal.μIso opFunctor Y₁ X₂).symm (Functor.Monoidal.μIso opFunctor X₁ Y₂).symm (Iso.refl _)
    (by
      change opFunctor.map (f₁ ▷ X₂) ≫ _ = _ ≫ (opFunctor.map f₁ ▷ opFunctor.obj X₂)
      simp)
    (by
      change opFunctor.map (X₁ ◁ f₂) ≫ _ = _ ≫ (opFunctor.obj X₁ ◁ opFunctor.map f₂)
      simp)
    ((Category.comp_id _).trans (Functor.Monoidal.δ_μ_assoc opFunctor _ _ _).symm)
    ((Category.comp_id _).trans (Functor.Monoidal.δ_μ_assoc opFunctor _ _ _).symm)
  ι := opFunctor.map sq.ι ≫ Functor.OplaxMonoidal.δ opFunctor Y₁ Y₂
  inl_ι := by
    change (μ _ _ ≫ opFunctor.map sq.inl) ≫ opFunctor.map sq.ι ≫ Functor.OplaxMonoidal.δ opFunctor Y₁ Y₂ =
      opFunctor.obj Y₁ ◁ opFunctor.map f₂
    rw [Category.assoc, ← opFunctor.map_comp_assoc, sq.inl_ι]
    change μ _ _ ≫ opFunctor.map (Y₁ ◁ f₂) ≫ _ = _
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  inr_ι := by
    change (μ _ _ ≫ opFunctor.map sq.inr) ≫ opFunctor.map sq.ι ≫ Functor.OplaxMonoidal.δ opFunctor Y₁ Y₂ =
      opFunctor.map f₁ ▷ opFunctor.obj Y₂
    rw [Category.assoc, ← opFunctor.map_comp_assoc, sq.inr_ι]
    change μ _ _ ≫ opFunctor.map (f₁ ▷ Y₂) ≫ _ = _
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- The reversed pushout-product is the reversal of the pushout-product. -/
noncomputable def pushoutObjObjOpArrowIso (sq : (curriedTensor SSet.{u}).PushoutObjObj f₁ f₂) :
    Arrow.mk (opFunctor.map sq.ι) ≅ Arrow.mk (pushoutObjObjOp sq).ι :=
  Arrow.isoMk (Iso.refl _) (Functor.Monoidal.μIso opFunctor Y₁ Y₂).symm ((Category.id_comp _).symm.trans rfl).symm

end PushoutOp

/-! ### The left cylinder -/

lemma rightAnodyne_op_horn10 : rightAnodyne.{u} (opFunctor.map (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι) :=
  (rightAnodyne.{u}.arrow_mk_iso_iff (hornOpArrowIso 1 0)).2 (rightAnodyne.horn_ι (n := 0) (Fin.rev 0) (by decide))

/-- **The left cylinder of a monomorphism is left anodyne**:
`(C × {0}) ∪ (A × Δ[1]) ↪ C × Δ[1]` is in the saturation of the left horns. -/
theorem leftAnodyne_leftCylinder {A C : SSet.{u}} (i : A ⟶ C) [Mono i]
    (sq : (curriedTensor SSet.{u}).PushoutObjObj i (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι) :
    leftAnodyne sq.ι := by
  apply leftAnodyne_of_rightAnodyne_op
  haveI : Mono (opFunctor.map i) := (opEquivalence.functor).map_mono i
  refine (rightAnodyne.{u}.arrow_mk_iso_iff (pushoutObjObjOpArrowIso sq)).2 ?_
  exact rightAnodyne_pushoutObjObjι (pushoutObjObjOp sq) rightAnodyne_op_horn10

/-- **A left fibration lifts the left cylinder of any monomorphism**, over any prescribed base map,
with all of `A × Δ[1]` fixed (including `A = ∅` and no size restriction). -/
theorem leftFibration_lifts_leftCylinder {A C : SSet.{u}} (i : A ⟶ C) [Mono i]
    (sq : (curriedTensor SSet.{u}).PushoutObjObj i (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι)
    {E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p) : HasLiftingProperty sq.ι p :=
  leftAnodyne_leftCylinder i sq p hp

end StableAdams.SectionedFibrationClassification
