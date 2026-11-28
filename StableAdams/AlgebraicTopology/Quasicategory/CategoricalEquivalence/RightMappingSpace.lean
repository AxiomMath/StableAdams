module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyOfEdge
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightPinchCone
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightInnerFibration
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInversePostcomposition
import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.MappingSpaceFiber
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedReplete
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightPinch
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic inputs for the counit consequences

* `mapR_rIso`: the two conventions for right mapping spaces carry `mapR` to postcomposition;
* `mapR_weak_of_jInverse`: a map of quasicategories with a `J`-inverse is weak on every right mapping
  space `Map^R` (cores of `V^{Δ[1]}`, `V^{V_1}` → full mapping spaces → right pinch);
* `innerFibration_full`: an inner fibration restricted to a full simplicial subset (a simplex belongs
  iff its vertices do) is an inner fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.JInverseRightMappingSpace

open StableAdams.SectionedFibrationClassification SSet FunComplex QCat

universe u

/-! ### Right mapping spaces and `J`-inverses -/

lemma mapR_rIso {E B : SSet.{u}} (p : E ⟶ B) (x y : E _⦋0⦌) :
    OrdJoin.mapR p x y ≫ (RPinch.rIso (p.app _ y) (p.app _ x)).hom =
      (RPinch.rIso y x).hom ≫ CoherentMapRes.rmapPost p x y := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_)
  change SSet.yonedaEquiv (RPinch.jTop _ ≫ ((OrdJoin.mapR p x y).app U f).1.1) =
    p.app _ (SSet.yonedaEquiv (RPinch.jTop _ ≫ f.1.1))
  rw [OrdJoin.mapR_val, ← SSet.yonedaEquiv_comp, Category.assoc]

/-- **A `J`-inverse is weak on right mapping spaces.** -/
theorem mapR_weak_of_jInverse {V W : SSet.{u}} [V.Quasicategory] [W.Quasicategory] (f : V ⟶ W) (g : W ⟶ V)
    (A₁ : JHomotopy (f ≫ g) (𝟙 V)) (A₂ : JHomotopy (g ≫ f) (𝟙 W)) (a b : V _⦋0⦌) :
    SSetW.IsWeakEquivalence (OrdJoin.mapR f a b) := by
  have hΔ := (JEqv.coreMap_postMap_weak f g A₁ A₂ (Δ[1] : SSet.{u})).1
  have hV := (JEqv.coreMap_postMap_weak f g A₁ A₂
    ((MarkedY.V.{u} 1 : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})).1
  have hF : SSetW.IsWeakEquivalence (CoherentMapRes.fmapPost f a b) :=
    JEqv.fmapPost_weak (z := ![a, b]) f hΔ hV
  have hR : SSetW.IsWeakEquivalence (CoherentMapRes.rmapPost f a b) := by
    have h1 : SSetW.IsWeakEquivalence (MappingSpace.rightPinch a b ≫ CoherentMapRes.fmapPost f a b) :=
      (RPinch.rightPinch_weq a b).comp hF
    rw [RPinch.rightPinch_natural] at h1
    exact SSetW.IsWeakEquivalence.of_comp_left (RPinch.rightPinch_weq _ _) h1
  have h2 : SSetW.IsWeakEquivalence (OrdJoin.mapR f a b ≫ (RPinch.rIso (f.app _ b) (f.app _ a)).hom) := by
    rw [mapR_rIso]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp hR
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h2

/-! ### Inner fibrations and full simplicial subsets -/

/-- **An inner fibration restricted to a full simplicial subset is an inner fibration**: an inner horn
contains every vertex of its simplex, so the filler has its vertices, hence itself, in the subset. -/
theorem innerFibration_full {E B : SSet.{u}} (p : E ⟶ B) [InnerFibration p] {S : E.Subcomplex}
    (hS : CTest.IsFull S) : InnerFibration (S.ι ≫ p) := by
  constructor
  intro _ _ j hj
  obtain ⟨i, h0, hn⟩ := hj
  constructor
  intro a b sq
  have : HasLiftingProperty (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι p :=
    mem_innerFibrations p _ ⟨i, h0, hn⟩
  let sq' : CommSq (a ≫ S.ι) (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι p b :=
    ⟨by rw [Category.assoc, sq.w]⟩
  let l := sq'.lift
  have hv : ∀ x : (Δ[_] : SSet.{u}) _⦋0⦌, l.app _ x ∈ S.obj (op ⦋0⦌) := by
    intro x
    have h := congrArg (fun F => F.app _ (⟨x, MarkedFun.vertex_mem_horn i x⟩ :
      ((Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌)) sq'.fac_left
    change l.app _ x = (a.app _ _).1 at h
    rw [h]
    exact (a.app _ _).2
  have hl : ∀ {U : SimplexCategoryᵒᵖ} (x : (Δ[_] : SSet.{u}).obj U), l.app U x ∈ S.obj U := by
    intro U x
    refine hS _ fun k => ?_
    rw [← NatTrans.naturality_apply]
    exact hv _
  let L : (Δ[_] : SSet.{u}) ⟶ (S : SSet.{u}) :=
    Subcomplex.lift l (by rintro U _ ⟨x, rfl⟩; exact hl x)
  refine ⟨⟨{ l := L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono S.ι, Category.assoc]
    exact sq'.fac_left
  · rw [← Category.assoc]
    exact sq'.fac_right

instance mono_from_Δ0 {K : SSet.{u}} (i : (Δ[0] : SSet.{u}) ⟶ K) : Mono i := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [CategoryTheory.mono_iff_injective]
  intro a b _
  exact ProductCone.stdSimplex_zero_ext _ _

end StableAdams.GammaSpaceHomotopyTheory.JInverseRightMappingSpace
