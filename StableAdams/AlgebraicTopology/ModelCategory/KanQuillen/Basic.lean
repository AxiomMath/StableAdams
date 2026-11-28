module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.MonomorphismStability

@[expose] public section

/-!
# The Kan–Quillen structure: small object argument and unconditional axioms

For the boundary inclusions `I` and horn inclusions `J`:

* `I` permits the small object argument, `I.rlp.llp` is the class of monomorphisms, and
  `I.rlp ≤ J.rlp`; there are functorial factorizations `(mono, I.rlp)` and
  `(J.rlp.llp, J.rlp)`;
* the class `SSetW.weakEquivalences` (realization is a weak homotopy equivalence) has the
  2-out-of-3 property and is stable under retracts.

The small-object part is adapted from J. Riou's `topcat-model-category`, revision `6c0c356`,
`TopCatModelCategory/SSet/SmallObject.lean`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SmallObject Simplicial
open scoped Topology.Homotopy

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance isSmall_I : MorphismProperty.IsSmall.{u} I.{u} := isSmall_ofHoms ..

instance isCardinalForSmallObjectArgument_I :
    IsCardinalForSmallObjectArgument I.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      obtain ⟨n⟩ := hi
      infer_instance
    infer_instance

instance hasSmallObjectArgument_I : HasSmallObjectArgument.{u} I.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- **The cofibrations are the `I`-cofibrations**: `I.rlp.llp` is the class of monomorphisms. -/
lemma llp_rlp_I : I.{u}.rlp.llp = monomorphisms SSet.{u} := by
  apply le_antisymm
  · rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0]
    have := StableAdams.GammaSpaceHomotopyTheory.SliceColimits.monomorphisms_stable.{u}
    obtain ⟨h1, h2, h3⟩ := this
    refine (retracts_monotone ?_).trans (retracts_le _)
    exact (transfiniteCompositionsOfShape_monotone ℕ
      ((pushouts_monotone (coproducts_le_iff.2 I_le_monomorphisms)).trans (MorphismProperty.pushouts_le (P := monomorphisms SSet.{u})))).trans
      (transfiniteCompositionsOfShape_le _ ℕ)
  · rw [← rlp_monomorphisms]
    apply le_llp_rlp

/-- Maps with the right lifting property against boundary inclusions lift against horns. -/
lemma rlp_I_le_rlp_J : I.{u}.rlp ≤ J.{u}.rlp := by
  rw [← le_llp_iff_le_rlp, llp_rlp_I]
  exact J_le_monomorphisms

/-- Anodyne extensions are monomorphisms. -/
lemma anodyneExtensions_le_monomorphisms : anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
  rw [anodyneExtensions_eq_llp_rlp, ← llp_rlp_I]
  exact antitone_llp rlp_I_le_rlp_J

instance hasFunctorialFactorization_mono :
    HasFunctorialFactorization (monomorphisms SSet.{u}) I.{u}.rlp where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData I.{u}.rlp.llp I.rlp).ofLE (by rw [llp_rlp_I]) le_rfl⟩

instance hasFunctorialFactorization_anodyne :
    HasFunctorialFactorization anodyneExtensions.{u} (fibrations SSet.{u}) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData J.{u}.rlp.llp J.rlp).ofLE
      (by rw [anodyneExtensions_eq_llp_rlp]) (by rw [fibrations_eq])⟩

end KanQuillen

/-! ### Retracts and 2-out-of-3 for weak homotopy equivalences -/

namespace IsWeakHomotopyEquivalence

variable {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

/-- **Weak homotopy equivalences are stable under retracts.** -/
theorem of_retract {f : C(A, B)} {g : C(A', B')} (il : C(A, A')) (ir : C(B, B'))
    (rl : C(A', A)) (rr : C(B', B)) (hi : ∀ a, g (il a) = ir (f a))
    (hr : ∀ a', f (rl a') = rr (g a')) (hl : ∀ a, rl (il a) = a) (hrr : ∀ b, rr (ir b) = b)
    (hg : IsWeakHomotopyEquivalence g) : IsWeakHomotopyEquivalence f := by
  have ei : ir.comp f = g.comp il := by ext a; exact (hi a).symm
  have er : f.comp rl = rr.comp g := by ext a; exact hr a
  have el : rl.comp il = ContinuousMap.id A := by ext a; exact hl a
  have err : rr.comp ir = ContinuousMap.id B := by ext a; exact hrr a
  refine ⟨⟨fun a a' h => ?_, fun b => ?_⟩, fun n x => ⟨fun a a' h => ?_, fun b => ?_⟩⟩
  · have h1 := congrArg (zerothMap ir) h
    rw [← Function.comp_apply (f := zerothMap ir), ← Function.comp_apply (f := zerothMap ir),
      ← zerothMap_comp, ei, zerothMap_comp] at h1
    have h2 := congrArg (zerothMap rl) (hg.1.injective h1)
    rw [← Function.comp_apply (f := zerothMap rl), ← Function.comp_apply (f := zerothMap rl),
      ← zerothMap_comp, el, zerothMap_id] at h2
    exact h2
  · obtain ⟨a', ha'⟩ := hg.1.surjective (zerothMap ir b)
    refine ⟨zerothMap rl a', ?_⟩
    rw [← Function.comp_apply (f := zerothMap f), ← zerothMap_comp, er, zerothMap_comp,
      Function.comp_apply, ha', ← Function.comp_apply (f := zerothMap rr), ← zerothMap_comp, err,
      zerothMap_id]
    rfl
  · induction a using Quotient.inductionOn with | h p => ?_
    induction a' using Quotient.inductionOn with | h q => ?_
    have hpq : ContinuousMap.HomotopicRel (f.comp p.1) (f.comp q.1)
        (Cube.boundary (Fin (n + 1))) := Quotient.exact h
    have h1 := hpq.comp_continuousMap ir
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, ei, ContinuousMap.comp_assoc,
      ContinuousMap.comp_assoc] at h1
    have h2 : homotopyGroupMap (Fin (n + 1)) g (il x)
        (homotopyGroupMap (Fin (n + 1)) il x (Quotient.mk _ p)) =
        homotopyGroupMap (Fin (n + 1)) g (il x)
          (homotopyGroupMap (Fin (n + 1)) il x (Quotient.mk _ q)) := Quotient.sound h1
    have h3 : ContinuousMap.HomotopicRel (il.comp p.1) (il.comp q.1)
        (Cube.boundary (Fin (n + 1))) := Quotient.exact ((hg.2 n (il x)).injective h2)
    have h4 := h3.comp_continuousMap rl
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, el, ContinuousMap.id_comp,
      ContinuousMap.id_comp] at h4
    exact Quotient.sound h4
  · induction b using Quotient.inductionOn with | h β => ?_
    let β' : Ω^ (Fin (n + 1)) B' (g (il x)) :=
      ⟨ir.comp β.1, fun z hz => by
        change ir (β.1 z) = g (il x)
        rw [β.2 z hz, hi]⟩
    obtain ⟨a', ha'⟩ := (hg.2 n (il x)).surjective (Quotient.mk _ β')
    induction a' using Quotient.inductionOn with | h α' => ?_
    have h1 : ContinuousMap.HomotopicRel (g.comp α'.1) (ir.comp β.1)
        (Cube.boundary (Fin (n + 1))) := Quotient.exact ha'
    let α : Ω^ (Fin (n + 1)) A x :=
      ⟨rl.comp α'.1, fun z hz => by
        change rl (α'.1 z) = x
        rw [α'.2 z hz, hl]⟩
    refine ⟨Quotient.mk _ α, Quotient.sound ?_⟩
    have h2 := h1.comp_continuousMap rr
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, ← er, err,
      ContinuousMap.id_comp, ContinuousMap.comp_assoc] at h2
    exact h2

end IsWeakHomotopyEquivalence

namespace SSetW

open SSet

lemma toTop_apply_of_comp_eq {A B C D : SSet.{u}} {f₁ : A ⟶ B} {f₂ : B ⟶ D} {g₁ : A ⟶ C}
    {g₂ : C ⟶ D} (h : f₁ ≫ f₂ = g₁ ≫ g₂) (a : |A|) :
    SSet.toTop.map f₂ (SSet.toTop.map f₁ a) = SSet.toTop.map g₂ (SSet.toTop.map g₁ a) := by
  have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h) a
  simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using this

lemma toTop_apply_of_comp_eq_id {A B : SSet.{u}} {f : A ⟶ B} {g : B ⟶ A} (h : f ≫ g = 𝟙 A)
    (a : |A|) : SSet.toTop.map g (SSet.toTop.map f a) = a := by
  have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h) a
  rw [Functor.map_comp, ConcreteCategory.comp_apply, CategoryTheory.Functor.map_id] at this
  exact this

instance : (weakEquivalences.{u}).IsStableUnderRetracts where
  of_retract h hg :=
    IsWeakHomotopyEquivalence.of_retract (SSet.toTop.map h.i.left).hom
      (SSet.toTop.map h.i.right).hom (SSet.toTop.map h.r.left).hom (SSet.toTop.map h.r.right).hom
      (toTop_apply_of_comp_eq h.i_w) (toTop_apply_of_comp_eq h.r_w)
      (toTop_apply_of_comp_eq_id h.retract_left) (toTop_apply_of_comp_eq_id h.retract_right) hg


end SSetW


end StableAdams.GammaSpaceHomotopyTheory
