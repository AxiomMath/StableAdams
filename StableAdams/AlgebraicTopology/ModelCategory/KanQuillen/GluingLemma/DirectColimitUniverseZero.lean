module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.ReedyColimitUniverseZero
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.DirectCategory
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.TrivialClasses
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak invariance of direct, sequential and coproduct colimits

Instances of the Reedy colimit invariance (`MonoGlue.colim_weq`): for a direct Reedy category
(all inverse maps identities) constant diagrams of fibrations are Reedy fibrations, so colimits of
objectwise weak equivalences between diagrams with monomorphic latching maps are weak; sequential
diagrams of monomorphisms (latching map at `n + 1` is the arrow `X_n → X_{n+1}`) and arbitrary
coproducts (discrete index, empty latching) are special cases.

Support for the external record `simplicial-mono-colimit-weak-gluing` (gamma-spaces section).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace MonoGlue

open Reedy StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Direct

variable {R : Type} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

attribute [local instance] Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small in
/-- **Direct categories**: constant diagrams of fibrations are Reedy fibrations. -/
theorem constFib_of_direct (hW₁ : ∀ ⦃X Y : R⦄ (f : X ⟶ Y), W₁ f → MorphismProperty.identities R f) :
    ConstFib r := by
  intro E B p hp x
  rw [fibrations_eq_rlp]
  intro A A' i hi
  have : HasLiftingProperty i p := (fibrations_eq_rlp (C := SSet.{0}) ▸ (HomotopicalAlgebra.fibration_iff p).1 hp) i hi
  exact hasLiftingProperty_relMatch_const r hW₁ p i x

lemma mono_of_isInitial {X Y : SSet.{0}} (hX : IsInitial X) (f : X ⟶ Y) : Mono f := by
  have : f = (hX.uniqueUpToIso initialIsInitial).hom ≫ initial.to Y := hX.hom_ext _ _
  rw [this]
  infer_instance

/-- Empty latching index: the latching map is mono. -/
lemma latchMap_mono_of_isEmpty (X : R ⥤ SSet.{0}) (x : R) [IsEmpty (LatchObj W₂ x)] :
    Mono (latchMap r X x) :=
  mono_of_isInitial (IsInitial.ofUniqueHom
    (fun Y => colimit.desc _ ⟨Y, { app := fun a => isEmptyElim a, naturality := fun a => isEmptyElim a }⟩)
    (fun Y f => colimit.hom_ext fun a => isEmptyElim a)) _

/-- **Direct colimit invariance.** -/
theorem direct_colim_weq (hW₁ : ∀ ⦃X Y : R⦄ (f : X ⟶ Y), W₁ f → MorphismProperty.identities R f)
    {X Y : ReedyDiagram r SSet.{0}} (hX : ∀ x, Mono (latchMap r (obj' r X) x))
    (hY : ∀ x, Mono (latchMap r (obj' r Y) x)) (f : X ⟶ Y) (hf : ∀ x, SSetW.IsWeakEquivalence (f.app x)) :
    SSetW.IsWeakEquivalence (colimMap (toF r f)) := by
  haveI := isCofibrant_of_latchMap_mono r X hX
  haveI := isCofibrant_of_latchMap_mono r Y hY
  exact colim_weq (constFib_of_direct r hW₁) f hf

end Direct

/-! ### Coproducts -/

section Discrete

variable (J : Type)

lemma discrete_identities {a b : Discrete J} (f : a ⟶ b) : MorphismProperty.identities _ f := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain rfl : a = b := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  exact MorphismProperty.ofHoms.mk _

/-- The discrete Reedy structure (every map an identity, degree `0`). -/
def discreteReedy : ReedyStructure (MorphismProperty.identities (Discrete J)) ⊤ ℕ where
  deg _ := 0
  lt₁ _ hf hf' := absurd hf hf'
  lt₂ f _ hf' := absurd (discrete_identities J f) hf'
  nonempty_unique f := ⟨{
    default := ⟨_, 𝟙 _, f, Category.id_comp _, MorphismProperty.ofHoms.mk _, trivial⟩
    uniq := fun fac => by
      rcases fac with ⟨Z, i, p, fac, hi, hp⟩
      cases hi
      rw [Category.id_comp] at fac
      subst fac
      rfl }⟩

instance (x : Discrete J) : IsEmpty (LatchObj (⊤ : MorphismProperty (Discrete J)) x) :=
  ⟨fun a => a.ne (discrete_identities J a.hom)⟩

/-- **Arbitrary coproducts of weak equivalences are weak.** -/
theorem coproduct_weq {X Y : J → SSet.{0}} (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, SSetW.IsWeakEquivalence (f j)) :
    SSetW.IsWeakEquivalence (Limits.Sigma.map f) := by
  have := direct_colim_weq (discreteReedy J) (fun _ _ _ h => h)
    (X := (Discrete.functor X : Discrete J ⥤ SSet.{0})) (Y := (Discrete.functor Y : Discrete J ⥤ SSet.{0}))
    (fun x => latchMap_mono_of_isEmpty (discreteReedy J) _ x) (fun x => latchMap_mono_of_isEmpty (discreteReedy J) _ x)
    (Discrete.natTrans fun j => f j.as) (fun j => hf j.as)
  exact this

end Discrete

/-! ### Sequential colimits -/

section Seq

lemma nat_identities {a b : ℕ} (f : a ⟶ b) (h : a = b) : MorphismProperty.identities ℕ f := by
  subst h
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  exact MorphismProperty.ofHoms.mk _

/-- The direct Reedy structure on `ℕ` (degree the identity). -/
def natReedy : ReedyStructure (MorphismProperty.identities ℕ) ⊤ ℕ where
  deg n := n
  lt₁ _ hf hf' := absurd hf hf'
  lt₂ {a b} f _ hf' := lt_of_le_of_ne (leOfHom f) fun h => hf' (nat_identities f h)
  nonempty_unique f := ⟨{
    default := ⟨_, 𝟙 _, f, Category.id_comp _, MorphismProperty.ofHoms.mk _, trivial⟩
    uniq := fun fac => by
      rcases fac with ⟨Z, i, p, fac, hi, hp⟩
      cases hi
      rw [Category.id_comp] at fac
      subst fac
      rfl }⟩

lemma latchObj_src_le {k : ℕ} (a : LatchObj (⊤ : MorphismProperty ℕ) (k + 1)) : a.src ≤ k := by
  have := a.deg_lt (r := natReedy)
  change a.src < k + 1 at this
  omega

/-- The last proper stage `k → k + 1`. -/
def lastObj (k : ℕ) : LatchObj (⊤ : MorphismProperty ℕ) (k + 1) :=
  ⟨k, homOfLE (Nat.le_succ k), trivial, fun h => by
    have key : ∀ {a b : ℕ} (g : a ⟶ b), MorphismProperty.identities ℕ g → a = b := by
      rintro a b g ⟨_⟩; rfl
    have := key _ h
    omega⟩

/-- `k → k + 1` is terminal in the latching index of `k + 1`. -/
def lastObj_isTerminal (k : ℕ) : IsTerminal (lastObj k) :=
  IsTerminal.ofUniqueHom (fun a => ⟨homOfLE (latchObj_src_le a), trivial, Subsingleton.elim _ _⟩)
    (fun _ _ => LatchObj.hom_ext (Subsingleton.elim _ _))

instance : IsEmpty (LatchObj (⊤ : MorphismProperty ℕ) 0) :=
  ⟨fun a => by have := a.deg_lt (r := natReedy); change a.src < 0 at this; omega⟩

/-- **Sequential mono diagrams have monomorphic latching maps.** -/
lemma seq_latchMap_mono (X : ℕ ⥤ SSet.{0}) (hX : ∀ n, Mono (X.map (homOfLE (Nat.le_succ n)))) (n : ℕ) :
    Mono (latchMap natReedy X n) := by
  cases n with
  | zero => exact latchMap_mono_of_isEmpty natReedy X 0
  | succ k =>
    haveI : IsIso (latchι natReedy (restr natReedy X (natReedy.deg (k + 1))) le_rfl (lastObj k)) :=
      isIso_ι_of_isTerminal (lastObj_isTerminal k)
        (latchDiag natReedy (x := k + 1) le_rfl ⋙ restr natReedy X (natReedy.deg (k + 1)))
    have e : latchMap natReedy X (k + 1) = inv (latchι natReedy (restr natReedy X (natReedy.deg (k + 1))) le_rfl
        (lastObj k)) ≫ X.map (homOfLE (Nat.le_succ k)) := by
      rw [IsIso.eq_inv_comp, latchι_latchMap]
      rfl
    rw [e]
    exact (monomorphisms SSet.{0}).comp_mem _ _ (monomorphisms.infer_property _) (hX k)

/-- **Sequential colimits of objectwise weak maps between mono sequences are weak.** -/
theorem seq_colim_weq {X Y : ℕ ⥤ SSet.{0}} (hX : ∀ n, Mono (X.map (homOfLE (Nat.le_succ n))))
    (hY : ∀ n, Mono (Y.map (homOfLE (Nat.le_succ n)))) (f : X ⟶ Y)
    (hf : ∀ n, SSetW.IsWeakEquivalence (f.app n)) : SSetW.IsWeakEquivalence (colimMap f) :=
  direct_colim_weq natReedy (fun _ _ _ h => h) (X := X) (Y := Y) (seq_latchMap_mono X hX) (seq_latchMap_mono Y hY)
    f hf

end Seq

end MonoGlue

end StableAdams.SectionedFibrationClassification
