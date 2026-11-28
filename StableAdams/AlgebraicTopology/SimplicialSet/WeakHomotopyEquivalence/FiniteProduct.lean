module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.TrivialClasses
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite products preserve Kan–Quillen weak equivalences

`- × K` sends trivial cofibrations (= anodyne extensions) to anodyne extensions, which are weak equivalences;
every simplicial set is cofibrant, so Ken Brown's factorization shows `- × K` preserves all weak equivalences.
Hence binary, and then finite, products of weak equivalences are weak, with no Kan hypotheses.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Simplicial

namespace StableAdams.SectionedFibrationClassification

namespace ProdWeak

open StableAdams.GammaSpaceHomotopyTheory SSet SSet.modelCategoryQuillen

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

instance (X : SSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
  infer_instance

lemma weq_whiskerRight_of_trivCof (K : SSet.{u}) {A B : SSet.{u}} (g : A ⟶ B) [Cofibration g] [WeakEquivalence g] :
    SSetW.IsWeakEquivalence (g ▷ K) := by
  have h : trivialCofibrations SSet.{u} g := (mem_trivialCofibrations_iff g).2 ⟨inferInstance, inferInstance⟩
  rw [Reedy.trivialCofibrations_eq_llp] at h
  exact KanQuillen.anodyneExtensions_le_weakEquivalences _ (anodyneExtensions.whiskerRight h K)

/-- **`X ↦ X × K` preserves weak equivalences.** -/
theorem weq_whiskerRight (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (f ▷ K) := by
  have : WeakEquivalence f := (KanQuillen.weakEquivalence_iff _).2 hf
  obtain ⟨h⟩ : Nonempty (CofibrantBrownFactorization f) := inferInstance
  have : Cofibration h.i := (HomotopicalAlgebra.cofibration_iff _).2 h.hi
  have hi := weq_whiskerRight_of_trivCof K h.i
  have hs := weq_whiskerRight_of_trivCof K h.s
  have := (KanQuillen.weakEquivalence_iff _).2 hi
  have := (KanQuillen.weakEquivalence_iff _).2 hs
  have e1 : (h.s ▷ K) ≫ (h.p ▷ K) = 𝟙 _ := by rw [← comp_whiskerRight, h.s_p, id_whiskerRight]
  have : WeakEquivalence (𝟙 (Y ⊗ K)) :=
    ((KQ.fibration_weakEquivalence_iff _).2 (MorphismProperty.rlp_of_isIso _ _)).2
  have : WeakEquivalence ((h.s ▷ K) ≫ (h.p ▷ K)) := by rw [e1]; infer_instance
  have := weakEquivalence_of_precomp (h.s ▷ K) (h.p ▷ K)
  have e2 : f ▷ K = (h.i ▷ K) ≫ (h.p ▷ K) := by rw [← comp_whiskerRight, h.fac]
  rw [← KanQuillen.weakEquivalence_iff, e2]
  infer_instance

/-- **`X ↦ K × X` preserves weak equivalences.** -/
theorem weq_whiskerLeft (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (K ◁ f) := by
  have e : K ◁ f = (β_ K X).hom ≫ (f ▷ K) ≫ (β_ K Y).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((weq_whiskerRight K f hf).comp (SSetW.isWeakEquivalence_of_isIso _))

/-- **Binary products of weak equivalences are weak.** -/
theorem weq_tensorHom {X Y X' Y' : SSet.{u}} (f : X ⟶ Y) (g : X' ⟶ Y') (hf : SSetW.IsWeakEquivalence f)
    (hg : SSetW.IsWeakEquivalence g) : SSetW.IsWeakEquivalence (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (weq_whiskerRight X' f hf).comp (weq_whiskerLeft Y g hg)

/-! ### Finite products -/

/-- `∏ X ≅ X 0 × ∏ (X ∘ succ)`. -/
noncomputable def piSuccIso {n : ℕ} (X : Fin (n + 1) → SSet.{u}) :
    ∏ᶜ X ≅ X 0 ⊗ ∏ᶜ (fun i : Fin n => X i.succ) where
  hom := CartesianMonoidalCategory.lift (Pi.π X 0) (Pi.lift fun i => Pi.π X i.succ)
  inv := Pi.lift (Fin.cases (CartesianMonoidalCategory.fst _ _)
    (fun i => CartesianMonoidalCategory.snd _ _ ≫ Pi.π (fun i : Fin n => X i.succ) i))
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · refine Pi.hom_ext _ _ fun i => ?_
      simp

lemma piSuccIso_nat {n : ℕ} {X Y : Fin (n + 1) → SSet.{u}} (f : ∀ i, X i ⟶ Y i) :
    Limits.Pi.map f ≫ (piSuccIso Y).hom = (piSuccIso X).hom ≫ (f 0 ⊗ₘ Limits.Pi.map fun i : Fin n => f i.succ) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [piSuccIso]
  · refine Pi.hom_ext _ _ fun i => ?_
    simp [piSuccIso]

/-- Products over `Fin 0` are terminal. -/
noncomputable def piZeroIsTerminal (X : Fin 0 → SSet.{u}) : IsTerminal (∏ᶜ X) :=
  IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => i.elim0) (fun _ _ => Pi.hom_ext _ _ fun i => i.elim0)

/-- **Finite products of weak equivalences are weak** (no Kan hypotheses; the empty product is the identity of the
point). -/
theorem weq_piMap (n : ℕ) : ∀ {X Y : Fin n → SSet.{u}} (f : ∀ i, X i ⟶ Y i),
    (∀ i, SSetW.IsWeakEquivalence (f i)) → SSetW.IsWeakEquivalence (Limits.Pi.map f) := by
  induction n with
  | zero =>
    intro X Y f _
    have : IsIso (Limits.Pi.map f) := ⟨⟨(piZeroIsTerminal X).from _, (piZeroIsTerminal X).hom_ext _ _,
      (piZeroIsTerminal Y).hom_ext _ _⟩⟩
    exact SSetW.isWeakEquivalence_of_isIso _
  | succ n ih =>
    intro X Y f hf
    have h := weq_tensorHom (f 0) (Limits.Pi.map fun i : Fin n => f i.succ) (hf 0) (ih _ fun i => hf i.succ)
    have e : Limits.Pi.map f = (piSuccIso X).hom ≫ (f 0 ⊗ₘ Limits.Pi.map fun i : Fin n => f i.succ) ≫ (piSuccIso Y).inv := by
      rw [← Category.assoc, ← piSuccIso_nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (h.comp (SSetW.isWeakEquivalence_of_isIso _))

end ProdWeak

universe u

open ProdWeak in
/-- **Weak equivalences and finite products.** For every simplicial set `K`, `X ↦ X × K` preserves Kan–Quillen weak
equivalences; consequently binary and finite products of weak equivalences are weak, with no Kan hypotheses; the
empty product is the identity of the point. -/
theorem simplicial_finite_products_preserve_weak_equivalences :
    (∀ (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f ▷ K)) ∧
    (∀ {X Y X' Y' : SSet.{u}} (f : X ⟶ Y) (g : X' ⟶ Y'), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g → StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f ⊗ₘ g)) ∧
    (∀ (n : ℕ) {X Y : Fin n → SSet.{u}} (f : ∀ i, X i ⟶ Y i), (∀ i, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f i)) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Limits.Pi.map f)) :=
  ⟨fun K _ _ f hf => weq_whiskerRight K f hf, fun f g hf hg => weq_tensorHom f g hf hg,
    fun n _ _ f hf => weq_piMap n f hf⟩

end StableAdams.SectionedFibrationClassification
