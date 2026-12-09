module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.ModelStructure
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Limits of Reedy-fibrant diagrams over inverse Reedy categories

For a small Reedy category `R` with no nonidentity direct arrows (an *inverse* Reedy category),
every latching object is initial, so the constant-diagram functor sends monomorphisms (resp. trivial
cofibrations) of simplicial sets to Reedy cofibrations (resp. trivial Reedy cofibrations).  By adjoint
lifting along `const ⊣ lim`, the actual limit functor sends Reedy trivial fibrations to trivial
fibrations (`I.rlp`).  Ken Brown's fibrant factorization then shows that `lim` sends objectwise weak
maps between Reedy-fibrant diagrams to weak maps.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace KanLim

universe u

open Reedy StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small
  Reedy.hasPullbacks_of_small

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

/-- An inverse Reedy category: there are no nonidentity direct arrows. -/
def IsInverse (_r : ReedyStructure W₁ W₂ ℕ) : Prop :=
  ∀ ⦃a b : R⦄ (g : a ⟶ b), W₂ g → MorphismProperty.identities R g

variable {r}

lemma isEmpty_latchObj (hinv : IsInverse r) (x : R) : IsEmpty (LatchObj W₂ x) :=
  ⟨fun a => a.ne (hinv _ a.dir)⟩

/-- Over an inverse Reedy category every latching object is initial. -/
noncomputable def isInitialLatchF (hinv : IsInverse r) (F : R ⥤ SSet.{u}) (x : R) :
    IsInitial (latchF r F x) := by
  have := isEmpty_latchObj hinv x
  exact IsInitial.ofUniqueHom
    (fun Y => colimit.desc _
      { pt := Y
        ι := { app := fun a => isEmptyElim a, naturality := fun a => isEmptyElim a } })
    (fun Y m => latching_hom_ext r _ le_rfl fun a => isEmptyElim a)

lemma mono_relLatch_iff (hinv : IsInverse r) {F G : R ⥤ SSet.{u}} (f : F ⟶ G) (x : R) :
    Mono (relLatch r f x) ↔ Mono (f.app x) := by
  have : IsIso (latchFMap r f x) :=
    ⟨⟨(isInitialLatchF hinv G x).to _, (isInitialLatchF hinv F x).hom_ext _ _,
      (isInitialLatchF hinv G x).hom_ext _ _⟩⟩
  have h := inl_relLatch r f x
  constructor
  · intro _
    rw [← h]
    infer_instance
  · intro _
    have : relLatch r f x = inv (pushout.inl _ _) ≫ f.app x := by
      rw [← h, IsIso.inv_hom_id_assoc]
    rw [this]
    infer_instance

/-- A constant diagram, as a Reedy diagram. -/
abbrev constObj (r : ReedyStructure W₁ W₂ ℕ) (A : SSet.{u}) : ReedyDiagram r SSet.{u} :=
  (Functor.const R).obj A

/-- The constant diagram on a map, as a morphism of Reedy diagrams. -/
abbrev constR (r : ReedyStructure W₁ W₂ ℕ) {A B : SSet.{u}} (i : A ⟶ B) :
    constObj r A ⟶ constObj r B :=
  (Functor.const R).map i

/-- The underlying functor of a Reedy diagram. -/
abbrev und {r : ReedyStructure W₁ W₂ ℕ} (F : ReedyDiagram r SSet.{u}) : R ⥤ SSet.{u} := F

/-- The underlying natural transformation of a morphism of Reedy diagrams. -/
abbrev undMap {r : ReedyStructure W₁ W₂ ℕ} {F G : ReedyDiagram r SSet.{u}} (f : F ⟶ G) :
    und F ⟶ und G := f

lemma cofibration_constR (hinv : IsInverse r) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Cofibration (constR r i) := by
  rw [reedySSet_cofibration_iff]
  intro x
  rw [mono_relLatch_iff hinv]
  change Mono i
  infer_instance

lemma hasLiftingProperty_lim_of_trivialFibration (hinv : IsInverse r)
    {F G : ReedyDiagram r SSet.{u}} (p : F ⟶ G) [Fibration p] [WeakEquivalence p]
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i (lim.map (undMap p)) := by
  have := cofibration_constR hinv i
  have h : HasLiftingProperty (constR r i) p := ModelCategory.cm4b _ _
  exact (constLimAdj.hasLiftingProperty_iff i (undMap p)).1 h

/-- Over an inverse Reedy category, `lim` sends Reedy trivial fibrations to trivial fibrations. -/
lemma rlp_I_limMap_of_trivialFibration (hinv : IsInverse r)
    {F G : ReedyDiagram r SSet.{u}} (p : F ⟶ G) [Fibration p] [WeakEquivalence p] :
    I.rlp (limMap (undMap p)) := by
  rw [← SSet.rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  exact hasLiftingProperty_lim_of_trivialFibration hinv p i

/-- **Limits over an inverse Reedy category.** An objectwise weak map between Reedy-fibrant
diagrams of simplicial sets indexed by an inverse Reedy category induces a weak map of limits. -/
theorem weak_limMap_of_inverse (hinv : IsInverse r)
    {F G : ReedyDiagram r SSet.{u}} [IsFibrant F] [IsFibrant G] (f : F ⟶ G)
    (hf : ∀ x : R, SSetW.IsWeakEquivalence (f.app x)) :
    SSetW.IsWeakEquivalence (limMap (undMap f)) := by
  have : WeakEquivalence f := (reedySSet_weakEquivalence_iff r f).2 hf
  let h : FibrantBrownFactorization f := Classical.choice inferInstance
  have hp := KanQuillen.rlp_I_le_weakEquivalences _ (rlp_I_limMap_of_trivialFibration hinv h.p)
  have hr := KanQuillen.rlp_I_le_weakEquivalences _ (rlp_I_limMap_of_trivialFibration hinv h.r)
  have hir : limMap (undMap h.i) ≫ limMap (undMap h.r) =
      𝟙 _ := by
    rw [← lim_map, ← lim_map, ← Functor.map_comp]
    erw [h.i_r]
    exact lim.map_id _
  have hi : SSetW.IsWeakEquivalence (limMap (undMap h.i)) :=
    SSetW.IsWeakEquivalence.of_comp_left hr (by rw [hir]; exact SSetW.isWeakEquivalence_id _)
  have hfac : limMap (undMap f) =
      limMap (undMap h.i) ≫ limMap (undMap h.p) := by
    rw [← lim_map, ← lim_map, ← lim_map, ← Functor.map_comp]
    erw [h.fac]
  rw [hfac]
  exact hi.comp hp

end KanLim

end StableAdams.SectionedFibrationClassification
