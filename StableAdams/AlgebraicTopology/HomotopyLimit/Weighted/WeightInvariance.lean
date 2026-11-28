module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of weighted homs in the weight

**Theorem** (`whom_isWeakEquivalence`). Let `φ : A ⟶ B` be a map of projectively cofibrant
weights `J ⥤ SSet` which is objectwise a weak equivalence, and let `E` be objectwise Kan. Then
restriction `whom B E ⟶ whom A E` is a weak equivalence.

This is K. S. Brown's argument in the weight variable. Factor `(φ, 𝟙) : A ⨿ B ⟶ B` as a projective
cofibration `ι` followed by an objectwise trivial fibration `q`. Then both `ι ∘ inl` and
`ι ∘ inr` are projective cofibrations and objectwise weak equivalences, hence lie in
`Jproj.rlp.llp` (`llp_rlp_Jproj_of_weq`), so restriction along them is a trivial fibration
(`whom_rlp_I`).

`isProjCofibrant_overNerve`: the Bousfield–Kan weight `N(J/–)` is projectively cofibrant, by the
cellular lifting theorem `exists_lift`.
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial SSet MonoidalCategory
  Opposite StableAdams.GammaSpaceHomotopyTheory

open SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace Proj

variable {J : Type u₁} [Category.{v₁} J]

lemma whomMap_comp {A B C : J ⥤ SSet.{max u₁ v₁ w}} (f : A ⟶ B) (g : B ⟶ C)
    (E : J ⥤ SSet.{max u₁ v₁ w}) : whomMap (f ≫ g) E = whomMap g E ≫ whomMap f E := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change Functor.whiskerRight (f ≫ g) (tensorRight _) ≫
      (η : C ⋙ tensorRight (SSet.stdSimplex.obj n.unop) ⟶ E) =
    Functor.whiskerRight f (tensorRight _) ≫ Functor.whiskerRight g (tensorRight _) ≫ η
  rw [Functor.whiskerRight_comp]
  exact Category.assoc _ _ _

lemma whomMap_id (A E : J ⥤ SSet.{max u₁ v₁ w}) : whomMap (𝟙 A) E = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change Functor.whiskerRight (𝟙 A) (tensorRight _) ≫
      (η : A ⋙ tensorRight (SSet.stdSimplex.obj n.unop) ⟶ E) = η
  rw [Functor.whiskerRight_id']
  exact Category.id_comp _

/-- A weight is **projectively cofibrant**. -/
def IsProjCofibrant (A : J ⥤ SSet.{max u₁ v₁ w}) : Prop :=
  (Iproj.{w} J).rlp.llp (initial.to A)

/-- **Homotopy invariance of weighted homs in the weight.** -/
theorem whom_isWeakEquivalence {A B : J ⥤ SSet.{max u₁ v₁ w}} (φ : A ⟶ B)
    (hA : IsProjCofibrant.{w} A) (hB : IsProjCofibrant.{w} B)
    (hφ : ∀ j, SSetW.IsWeakEquivalence (φ.app j))
    (E : J ⥤ SSet.{max u₁ v₁ w}) (hE : ∀ j, KanComplex (E.obj j)) :
    SSetW.IsWeakEquivalence (whomMap φ E) := by
  let c : A ⨿ B ⟶ B := coprod.desc φ (𝟙 B)
  let F := (functorialFactorizationData (Iproj.{w} J).rlp.llp (Iproj.{w} J).rlp).factorizationData c
  have hpo := IsPushout.of_hasBinaryCoproduct' A B
  have hinl : (Iproj.{w} J).rlp.llp (coprod.inl : A ⟶ A ⨿ B) :=
    MorphismProperty.of_isPushout hpo hB
  have hinr : (Iproj.{w} J).rlp.llp (coprod.inr : B ⟶ A ⨿ B) :=
    MorphismProperty.of_isPushout hpo.flip hA
  have hqw : ∀ j, SSetW.IsWeakEquivalence (F.p.app j) := fun j =>
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ ((rlp_Iproj_iff F.p).1 F.hp j)
  let iA := coprod.inl ≫ F.i
  let iB := coprod.inr ≫ F.i
  have eA : iA ≫ F.p = φ := by
    change (coprod.inl ≫ F.i) ≫ F.p = φ
    rw [Category.assoc, F.fac]
    exact coprod.inl_desc _ _
  have eB : iB ≫ F.p = 𝟙 B := by
    change (coprod.inr ≫ F.i) ≫ F.p = 𝟙 B
    rw [Category.assoc, F.fac]
    exact coprod.inr_desc _ _
  have hAJ : (Jproj.{w} J).rlp.llp iA := by
    refine llp_rlp_Jproj_of_weq iA (MorphismProperty.comp_mem _ _ _ hinl F.hi) fun j => ?_
    refine SSetW.IsWeakEquivalence.of_comp_left (hqw j) ?_
    rw [← NatTrans.comp_app, eA]
    exact hφ j
  have hBJ : (Jproj.{w} J).rlp.llp iB := by
    refine llp_rlp_Jproj_of_weq iB (MorphismProperty.comp_mem _ _ _ hinr F.hi) fun j => ?_
    refine SSetW.IsWeakEquivalence.of_comp_left (hqw j) ?_
    rw [← NatTrans.comp_app, eB]
    exact SSetW.isWeakEquivalence_id _
  have wA : SSetW.IsWeakEquivalence (whomMap iA E) :=
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences.{max u₁ v₁ w} _ (whom_rlp_I iA hAJ E hE)
  have wB : SSetW.IsWeakEquivalence (whomMap iB E) :=
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences.{max u₁ v₁ w} _ (whom_rlp_I iB hBJ E hE)
  have wq : SSetW.IsWeakEquivalence (whomMap F.p E) := by
    refine SSetW.IsWeakEquivalence.of_comp_left wB ?_
    rw [← whomMap_comp, eB, whomMap_id]
    exact SSetW.isWeakEquivalence_id _
  rw [← eA, whomMap_comp]
  exact wq.comp wA

/-! ### Cofibrancy of the Bousfield–Kan weight -/

/-- The empty simplicial set (the empty subcomplex of `Δ[0]`). -/
abbrev emptyS : SSet.{max u₁ v₁ w} := ((⊥ : (Δ[0] : SSet.{max u₁ v₁ w}).Subcomplex) : SSet)

/-- **The weight `N(J/–) ⊗ Δ[0]` is projectively cofibrant.** -/
lemma isProjCofibrant_cyl0 : IsProjCofibrant.{w} (cyl.{w} (J := J) ⦋0⦌) := by
  intro E B p hp
  refine ⟨fun {f g} sq => ?_⟩
  have hpI := (rlp_Iproj_iff p).1 hp
  let i : emptyS.{w, v₁, u₁} ⟶ Δ[0] := (⊥ : (Δ[0] : SSet.{max u₁ v₁ w}).Subcomplex).ι
  have hempty : ∀ (j : J) (n : SimplexCategoryᵒᵖ),
      (((overNerve.{w} J).obj j ⊗ emptyS.{w, v₁, u₁}).obj n) → False :=
    fun _ _ x => x.2.2
  let u : overNerve.{w} J ⋙ tensorRight emptyS.{w, v₁, u₁} ⟶ E :=
    { app := fun j => Lift.fromEmpty (hempty j)
      naturality := fun _ _ _ => Lift.hom_ext_of_empty (hempty _) _ _ }
  have hl : ∀ (a : J) (d : ℕ), HasLiftingProperty (Lift.sqC.{w, v₁, u₁} i d).ι (p.app a) := by
    intro a d
    have := mono_sqC_ι.{w, v₁, u₁} i d
    have h := hpI a
    rw [← rlp_monomorphisms] at h
    exact h _ (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨W, -, hW⟩ := exists_lift i p hl u g (fun j => Lift.hom_ext_of_empty (hempty j) _ _)
  exact ⟨⟨{ l := W, fac_left := initial.hom_ext _ _, fac_right := hW }⟩⟩

/-- `N(J/–) ⊗ Δ[0] ≅ N(J/–)`. -/
def cyl0Iso : cyl.{w} (J := J) ⦋0⦌ ≅ overNerve.{w} J :=
  NatIso.ofComponents (fun j =>
    { hom := CartesianMonoidalCategory.fst _ _
      inv := CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp })
    (fun _ => rfl)

/-- **The Bousfield–Kan weight `N(J/–)` is projectively cofibrant.** -/
theorem isProjCofibrant_overNerve : IsProjCofibrant.{w} (overNerve.{w} J) := by
  have e : initial.to (overNerve.{w} J) = initial.to (cyl.{w} (J := J) ⦋0⦌) ≫ cyl0Iso.hom :=
    initial.hom_ext _ _
  unfold IsProjCofibrant
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ isProjCofibrant_cyl0
    (MorphismProperty.of_isIso _ _)

end Proj

end HoLim

end StableAdams.EtaleHomotopyType
