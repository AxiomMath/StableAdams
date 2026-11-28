module

public import Mathlib.CategoryTheory.Adhesive.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.ReedyColimitUniverseZero
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.DirectColimitUniverseZero
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.TrivialClasses
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The gluing lemma for pushouts along a monomorphism

The span category `0 → 1 (left), 0 → 2 (right)` is Reedy with degrees `right = 0`, `zero = 1`,
`left = 2`: the leg to `right` is inverse and the leg to `left` is direct. The matching object of a
constant diagram at `zero` is its value (through the inverse leg), so relative matching maps of a
constant map are isomorphisms at `zero` and the map itself elsewhere: constant diagrams of fibrations
are Reedy fibrations. A span is Reedy cofibrant exactly when its left leg is a monomorphism (the only
nonempty latching index is at `left`, with terminal object the left leg). Hence a map of spans that is
a weak equivalence at all three objects, with the left legs monomorphisms, induces a weak equivalence
of pushouts; in particular the Kan–Quillen model structure is left proper.

Support for the external record `simplicial-mono-colimit-weak-gluing` (gamma-spaces section).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace MonoGlue

open Reedy StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- Maps whose target is not `left`, or identities. -/
def W₁s : MorphismProperty WalkingSpan := fun X Y _ => Y ≠ WalkingSpan.left ∨ X = Y

/-- Maps whose target is not `right`, or identities. -/
def W₂s : MorphismProperty WalkingSpan := fun X Y _ => Y ≠ WalkingSpan.right ∨ X = Y

lemma hom_cases {X Y : WalkingSpan} (f : X ⟶ Y) : X = Y ∨ (X = WalkingSpan.zero ∧ Y ≠ WalkingSpan.zero) := by
  rcases f with _ | j
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, by simp⟩

instance : W₁s.IsMultiplicative where
  id_mem _ := Or.inr rfl
  comp_mem {X Y Z} f g hf hg := by
    rcases hom_cases f with h | ⟨h1, h2⟩
    · subst h; exact hg
    · rcases hom_cases g with h' | ⟨h3, -⟩
      · subst h'; exact hf
      · exact absurd h3 h2

instance : W₂s.IsMultiplicative where
  id_mem _ := Or.inr rfl
  comp_mem {X Y Z} f g hf hg := by
    rcases hom_cases f with h | ⟨h1, h2⟩
    · subst h; exact hg
    · rcases hom_cases g with h' | ⟨h3, -⟩
      · subst h'; exact hf
      · exact absurd h3 h2

/-- Degrees `right = 0`, `zero = 1`, `left = 2`. -/
def sdeg : WalkingSpan → ℕ
  | none => 1
  | some WalkingPair.left => 2
  | some WalkingPair.right => 0

lemma not_id_init {j : WalkingPair} : ¬ MorphismProperty.identities WalkingSpan (WidePushoutShape.Hom.init j) := by
  have key : ∀ {a b : WalkingSpan} (g : a ⟶ b), MorphismProperty.identities WalkingSpan g → a = b := by
    rintro a b g ⟨_⟩; rfl
  intro h
  exact absurd (key _ h) (by simp)

lemma id_identities (X : WalkingSpan) : MorphismProperty.identities WalkingSpan (WidePushoutShape.Hom.id X) :=
  MorphismProperty.ofHoms.mk X

/-- **The mixed Reedy structure on spans.** -/
def spanReedy : ReedyStructure W₁s W₂s ℕ where
  deg := sdeg
  lt₁ {X Y} f hf hf' := by
    rcases f with _ | j
    · exact absurd (id_identities _) hf'
    · rcases j with _ | _
      · exact absurd rfl (hf.resolve_right (by simp))
      · decide
  lt₂ {X Y} f hf hf' := by
    rcases f with _ | j
    · exact absurd (id_identities _) hf'
    · rcases j with _ | _
      · decide
      · exact absurd rfl (hf.resolve_right (by simp))
  nonempty_unique {X Y} f := by
    rcases f with _ | j
    · exact ⟨{ default := ⟨_, 𝟙 _, 𝟙 _, Category.id_comp _, Or.inr rfl, Or.inr rfl⟩
               uniq := fun fac => by
                 rcases fac with ⟨Z, i, p, fac, hi, hp⟩
                 rcases i with _ | k
                 · rcases p with _ | k'
                   · rfl
                 · rcases p with _ | k' }⟩
    · rcases j with _ | _
      · exact ⟨{ default := ⟨WalkingSpan.zero, 𝟙 _, WidePushoutShape.Hom.init _, Category.id_comp _, Or.inr rfl,
                   Or.inl (by intro h; injection h with h; cases h)⟩
                 uniq := fun fac => by
                   rcases fac with ⟨Z, i, p, fac, hi, hp⟩
                   rcases i with _ | k
                   · rcases p with _ | k'
                     · rfl
                   · rcases k with _ | _
                     · exact absurd rfl (hi.resolve_right (by simp))
                     · rcases p with _ | k' }⟩
      · exact ⟨{ default := ⟨WalkingSpan.right, WidePushoutShape.Hom.init _, 𝟙 _, Category.comp_id _,
                   Or.inl (by intro h; injection h with h; cases h), Or.inr rfl⟩
                 uniq := fun fac => by
                   rcases fac with ⟨Z, i, p, fac, hi, hp⟩
                   rcases i with _ | k
                   · rcases p with _ | k'
                     · exact absurd rfl (hp.resolve_right (by simp))
                   · rcases k with _ | _
                     · exact absurd rfl (hi.resolve_right (by simp))
                     · rcases p with _ | k'
                       · rfl }⟩

lemma span_hom_ext {X Y : WalkingSpan} (f g : X ⟶ Y) : f = g := by
  rcases f with _ | j <;> rcases g with _ | k
  · rfl
  · rfl

/-! ### Constant fibrations -/

section ConstFib

attribute [local instance] Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

variable {R : Type} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

/-- An empty matching index at `x`: the relative matching map of a constant map is that map. -/
lemma hasLiftingProperty_relMatch_const_of_isEmpty {A B : SSet.{0}} (p : A ⟶ B) {X Y : SSet.{0}} (i : X ⟶ Y)
    [HasLiftingProperty i p] (x : R) [IsEmpty (MatchObj W₁ x)] :
    HasLiftingProperty i (relMatch r ((Functor.const R).map p) x) := by
  have : IsIso (matchFMap r ((Functor.const R).map p) x) := by
    have : ∀ b, IsIso ((Functor.whiskerLeft (matchDiag r (le_refl (r.deg x)))
        (Functor.whiskerLeft (lt r (r.deg x)).ι ((Functor.const R).map p))).app b) := fun b => isEmptyElim b
    have : IsIso (Functor.whiskerLeft (matchDiag r (le_refl (r.deg x)))
        (Functor.whiskerLeft (lt r (r.deg x)).ι ((Functor.const R).map p))) := NatIso.isIso_of_isIso_app _
    show IsIso (limMap _)
    infer_instance
  refine (HasLiftingProperty.iff_of_arrow_iso_right i
    (Arrow.isoMk (f := Arrow.mk (relMatch r ((Functor.const R).map p) x)) (g := Arrow.mk p)
      (Iso.refl A) (asIso (pullback.fst (matchMap r ((Functor.const R).obj B) x)
      (matchFMap r ((Functor.const R).map p) x))) ?_)).2 inferInstance
  change 𝟙 _ ≫ p = relMatch r ((Functor.const R).map p) x ≫ pullback.fst _ _
  rw [Category.id_comp, relMatch_fst]
  rfl

end ConstFib

attribute [local instance] Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

instance (j : WalkingPair) : IsEmpty (MatchObj W₁s (some j)) :=
  ⟨fun b => by
    obtain ⟨tgt, hom, inv, ne⟩ := b
    rcases hom with _ | k
    exact ne (id_identities _)⟩

/-- The inverse leg `zero → right`. -/
def b0 : MatchObj W₁s WalkingSpan.zero :=
  ⟨WalkingSpan.right, WidePushoutShape.Hom.init _, Or.inl (by intro h; injection h with h; cases h), not_id_init⟩

/-- The inverse leg is initial in the matching index of `zero`. -/
def b0_isInitial : IsInitial b0 :=
  IsInitial.ofUniqueHom (fun b => by
      obtain ⟨tgt, hom, inv, ne⟩ := b
      rcases hom with _ | k
      · exact absurd (id_identities _) ne
      · rcases k with _ | _
        · exact absurd rfl (inv.resolve_right (by intro h; cases h))
        · exact ⟨𝟙 _, Or.inr rfl, span_hom_ext _ _⟩)
    (fun _ _ => MatchObj.hom_ext (span_hom_ext _ _))

lemma isIso_matchMap_const_zero (E : SSet.{0}) :
    IsIso (matchMap spanReedy ((Functor.const WalkingSpan).obj E) WalkingSpan.zero) := by
  have hπ : IsIso (matchπ spanReedy (restr spanReedy ((Functor.const WalkingSpan).obj E) (spanReedy.deg WalkingSpan.zero))
      le_rfl b0) :=
    isIso_π_of_isInitial b0_isInitial _
  have e := matchMap_matchπ spanReedy ((Functor.const WalkingSpan).obj E) WalkingSpan.zero b0
  have e' : matchMap spanReedy ((Functor.const WalkingSpan).obj E) WalkingSpan.zero =
      inv (matchπ spanReedy (restr spanReedy ((Functor.const WalkingSpan).obj E) (spanReedy.deg WalkingSpan.zero))
        le_rfl b0) :=
    IsIso.eq_inv_of_inv_hom_id (e.trans rfl)
  rw [e']
  infer_instance

/-- **Constant diagrams of fibrations are Reedy fibrations for the mixed span structure.** -/
theorem constFib_span : ConstFib spanReedy := by
  intro E B p hp x
  rw [fibrations_eq_rlp]
  intro A A' i hi
  have : HasLiftingProperty i p := (fibrations_eq_rlp (C := SSet.{0}) ▸ (HomotopicalAlgebra.fibration_iff p).1 hp) i hi
  rcases x with _ | j
  · haveI := isIso_matchMap_const_zero B
    haveI := isIso_matchMap_const_zero E
    have e : relMatch spanReedy ((Functor.const WalkingSpan).map p) WalkingSpan.zero =
        matchMap spanReedy ((Functor.const WalkingSpan).obj E) WalkingSpan.zero ≫ inv (pullback.snd _ _) := by
      rw [IsIso.eq_comp_inv, relMatch_snd]
    rw [e]
    infer_instance
  · exact hasLiftingProperty_relMatch_const_of_isEmpty spanReedy p i (some j)

/-! ### Cofibrant spans -/

instance : IsEmpty (LatchObj W₂s WalkingSpan.zero) :=
  ⟨fun a => by
    obtain ⟨src, hom, dir, ne⟩ := a
    rcases hom with _ | k
    exact ne (id_identities _)⟩

instance : IsEmpty (LatchObj W₂s WalkingSpan.right) :=
  ⟨fun a => by
    obtain ⟨src, hom, dir, ne⟩ := a
    rcases hom with _ | k
    · exact ne (id_identities _)
    · exact absurd rfl (dir.resolve_right (by intro h; cases h))⟩

/-- The direct leg `zero → left`. -/
def a0 : LatchObj W₂s WalkingSpan.left :=
  ⟨WalkingSpan.zero, WidePushoutShape.Hom.init _, Or.inl (by intro h; injection h with h; cases h), not_id_init⟩

/-- The direct leg is terminal in the latching index of `left`. -/
def a0_isTerminal : IsTerminal a0 :=
  IsTerminal.ofUniqueHom (fun a => by
      obtain ⟨src, hom, dir, ne⟩ := a
      rcases hom with _ | k
      · exact absurd (id_identities _) ne
      · exact ⟨𝟙 _, Or.inr rfl, span_hom_ext _ _⟩)
    (fun _ _ => LatchObj.hom_ext (span_hom_ext _ _))

/-- **A span with monomorphic left leg has monomorphic latching maps.** -/
lemma span_latchMap_mono (X : WalkingSpan ⥤ SSet.{0}) (hX : Mono (X.map WalkingSpan.Hom.fst)) (x : WalkingSpan) :
    Mono (latchMap spanReedy X x) := by
  rcases x with _ | j
  · exact latchMap_mono_of_isEmpty spanReedy X _
  · rcases j with _ | _
    · haveI : IsIso (latchι spanReedy (restr spanReedy X (spanReedy.deg WalkingSpan.left)) le_rfl a0) :=
        isIso_ι_of_isTerminal a0_isTerminal _
      have e : latchMap spanReedy X WalkingSpan.left =
          inv (latchι spanReedy (restr spanReedy X (spanReedy.deg WalkingSpan.left)) le_rfl a0) ≫
            X.map WalkingSpan.Hom.fst := by
        rw [IsIso.eq_inv_comp, latchι_latchMap]
        rfl
      rw [e]
      exact (monomorphisms SSet.{0}).comp_mem _ _ (monomorphisms.infer_property _) hX
    · exact latchMap_mono_of_isEmpty spanReedy X _

/-- **Span colimit invariance.** -/
theorem span_colim_weq {X Y : WalkingSpan ⥤ SSet.{0}} (hX : Mono (X.map WalkingSpan.Hom.fst))
    (hY : Mono (Y.map WalkingSpan.Hom.fst)) (f : X ⟶ Y) (hf : ∀ x, SSetW.IsWeakEquivalence (f.app x)) :
    SSetW.IsWeakEquivalence (colimMap f) := by
  haveI := isCofibrant_of_latchMap_mono spanReedy (X : ReedyDiagram spanReedy SSet.{0}) (span_latchMap_mono X hX)
  haveI := isCofibrant_of_latchMap_mono spanReedy (Y : ReedyDiagram spanReedy SSet.{0}) (span_latchMap_mono Y hY)
  exact colim_weq constFib_span (X := (X : ReedyDiagram spanReedy SSet.{0})) (Y := Y) f hf

/-- The map of spans determined by three compatible maps. -/
def spanMap {W X Y Z S T : SSet.{0}} (f₁ : S ⟶ W) (f₂ : S ⟶ X) (g₁ : T ⟶ Y) (g₂ : T ⟶ Z) (i₁ : W ⟶ Y)
    (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (eq₁ : f₁ ≫ i₁ = i₃ ≫ g₁) (eq₂ : f₂ ≫ i₂ = i₃ ≫ g₂) : span f₁ f₂ ⟶ span g₁ g₂ where
  app x := match x with
    | none => i₃
    | some WalkingPair.left => i₁
    | some WalkingPair.right => i₂
  naturality x y φ := by
    rcases φ with _ | j
    · simp
    · rcases j with _ | _
      · exact eq₁
      · exact eq₂

/-- **The gluing lemma.** A map of spans `W ← S → X` to `Y ← T → Z` which is a weak equivalence at all
three objects, with both legs `S → W`, `T → Y` monomorphisms, induces a weak equivalence of pushouts. -/
theorem pushout_weq {W X Y Z S T : SSet.{0}} (f₁ : S ⟶ W) (f₂ : S ⟶ X) (g₁ : T ⟶ Y) (g₂ : T ⟶ Z)
    [Mono f₁] [Mono g₁] (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (eq₁ : f₁ ≫ i₁ = i₃ ≫ g₁)
    (eq₂ : f₂ ≫ i₂ = i₃ ≫ g₂) (h₁ : SSetW.IsWeakEquivalence i₁) (h₂ : SSetW.IsWeakEquivalence i₂)
    (h₃ : SSetW.IsWeakEquivalence i₃) :
    SSetW.IsWeakEquivalence (pushout.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂) := by
  have e : pushout.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂ = colimMap (spanMap f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂) := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc]
      exact (ι_colimMap (spanMap f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂) WalkingSpan.left).symm
    · rw [pushout.inr_desc]
      exact (ι_colimMap (spanMap f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂) WalkingSpan.right).symm
  rw [e]
  refine span_colim_weq (by simpa using (inferInstance : Mono f₁)) (by simpa using (inferInstance : Mono g₁)) _ ?_
  rintro (_ | _ | _)
  · exact h₃
  · exact h₁
  · exact h₂

end MonoGlue

end StableAdams.SectionedFibrationClassification
