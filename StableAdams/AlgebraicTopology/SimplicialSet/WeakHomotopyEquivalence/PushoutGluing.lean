module

public import Mathlib.CategoryTheory.Adhesive.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.CofibrantColimit
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The gluing lemma for pushouts along a monomorphism

A map of spans of simplicial sets
which is a weak equivalence at the three objects induces a weak equivalence of pushouts as soon
as one corresponding leg is a monomorphism in both spans.

Proof (Hovey's cube lemma): the span category `C ← A → B` carries the Reedy structure with
`deg C = 0`, `deg A = 1`, `deg B = 2`, the map `A → C` lowering and `A → B` raising degrees.
A span with `A → B` mono is Reedy cofibrant, constant diagrams of fibrations are Reedy fibrant,
so the pushout functor preserves trivial cofibrations and Ken Brown's lemma applies
(`isWeakEquivalence_colimMap`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe w u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

open ReedyFunctorialFactorization Reedy Diagonal

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory
attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

section Matching

variable {D : Type w} [SmallCategory D] {W₁ W₂ : MorphismProperty D}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
  [HasColimitsOfSize.{w, w} SSet.{u}] [HasLimitsOfSize.{w, w} SSet.{u}]

/-- With no matching index, the relative matching map of a constant fibration is a fibration. -/
lemma fibration_relMatch_const_of_isEmpty (x : D) (h : IsEmpty (MatchObj W₁ x))
    {A B : SSet.{u}} (p : A ⟶ B) (hp : fibrations SSet.{u} p) :
    fibrations SSet.{u} (relMatch r ((Functor.const D).map p) x) := by
  have hI : IsIso (matchFMap r ((Functor.const D).map p) x) := by
    have : ∀ b, IsIso ((Functor.whiskerLeft (matchDiag r (le_refl (r.deg x)))
        (Functor.whiskerLeft (lt r (r.deg x)).ι ((Functor.const D).map p))).app b) :=
      fun b => isEmptyElim b
    have : IsIso (Functor.whiskerLeft (matchDiag r (le_refl (r.deg x)))
        (Functor.whiskerLeft (lt r (r.deg x)).ι ((Functor.const D).map p))) :=
      NatIso.isIso_of_isIso_app _
    unfold matchFMap matchingMap
    infer_instance
  have e : relMatch r ((Functor.const D).map p) x = p ≫ inv (pullback.fst _ _) := by
    rw [IsIso.eq_comp_inv, relMatch_fst]
    rfl
  rw [e]
  have : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
  exact (HomotopicalAlgebra.fibration_iff _).1 inferInstance

/-- If the matching index has an initial object, the matching map of a constant diagram is an
isomorphism. -/
lemma isIso_matchMap_const_of_isInitial (x : D) (b : MatchObj W₁ x) (hb : IsInitial b)
    (Z : SSet.{u}) : IsIso (matchMap r ((Functor.const D).obj Z) x) := by
  have : IsIso (matchπ r (restr r ((Functor.const D).obj Z) (r.deg x)) le_rfl b) :=
    isIso_π_of_isInitial hb _
  have e : matchMap r ((Functor.const D).obj Z) x =
      inv (matchπ r (restr r ((Functor.const D).obj Z) (r.deg x)) le_rfl b) :=
    IsIso.eq_inv_of_inv_hom_id (by rw [matchMap_matchπ]; rfl)
  rw [e]
  infer_instance

/-- If the matching index has an initial object, the relative matching map of a constant map is
an isomorphism, hence a fibration. -/
lemma fibration_relMatch_const_of_isInitial (x : D) (b : MatchObj W₁ x) (hb : IsInitial b)
    {A B : SSet.{u}} (p : A ⟶ B) :
    fibrations SSet.{u} (relMatch r ((Functor.const D).map p) x) := by
  have := isIso_matchMap_const_of_isInitial r x b hb B
  have := isIso_matchMap_const_of_isInitial r x b hb A
  have e : relMatch r ((Functor.const D).map p) x =
      matchMap r ((Functor.const D).obj A) x ≫ inv (pullback.snd _ _) := by
    rw [IsIso.eq_comp_inv, relMatch_snd]
  have : IsIso (relMatch r ((Functor.const D).map p) x) := by rw [e]; infer_instance
  exact (HomotopicalAlgebra.fibration_iff _).1 inferInstance

end Matching

section Span

/-- Degrees for Hovey's Reedy structure on `C ← A → B`: `deg C = 0`, `deg A = 1`, `deg B = 2`. -/
def spanDeg : WalkingSpan → ℕ
  | none => 1
  | some WalkingPair.left => 2
  | some WalkingPair.right => 0

/-- Degree-nonincreasing maps. -/
def spanW₁ : MorphismProperty WalkingSpan := fun X Y _ => spanDeg Y ≤ spanDeg X

/-- Degree-nondecreasing maps. -/
def spanW₂ : MorphismProperty WalkingSpan := fun X Y _ => spanDeg X ≤ spanDeg Y

instance : spanW₁.IsMultiplicative where
  id_mem _ := le_refl _
  comp_mem _ _ h₁ h₂ := le_trans h₂ h₁

instance : spanW₂.IsMultiplicative where
  id_mem _ := le_refl _
  comp_mem _ _ h₁ h₂ := le_trans h₁ h₂

lemma spanHom_cases {X Y : WalkingSpan} (f : X ⟶ Y) :
    identities WalkingSpan f ∨ spanDeg X ≠ spanDeg Y := by
  rcases X with _ | _ | _ <;> rcases Y with _ | _ | _ <;>
    first
    | (left; rw [Subsingleton.elim f (𝟙 _)]; exact MorphismProperty.ofHoms.mk _)
    | (right; decide)

lemma spanFac_Z {X Y : WalkingSpan} {f : X ⟶ Y} (fac : spanW₁.MapFactorizationData spanW₂ f) :
    fac.Z = if spanDeg Y ≤ spanDeg X then Y else X := by
  rcases fac with ⟨Z, i, p, -, hi, hp⟩
  change spanDeg Z ≤ spanDeg X at hi
  change spanDeg Z ≤ spanDeg Y at hp
  dsimp only
  rcases X with _ | _ | _ <;> rcases Y with _ | _ | _ <;> rcases Z with _ | _ | _ <;>
    first | rfl | (simp [spanDeg] at hi hp; done) | skip
  all_goals first | (change WidePushoutShape.Hom _ _ at p; cases p; done) | (change WidePushoutShape.Hom _ _ at i; cases i)

lemma spanFac_subsingleton {X Y : WalkingSpan} (f : X ⟶ Y) :
    Subsingleton (spanW₁.MapFactorizationData spanW₂ f) := by
  constructor
  intro a b
  have h := (spanFac_Z a).trans (spanFac_Z b).symm
  rcases a with ⟨Z, i, p, fac, hi, hp⟩
  rcases b with ⟨Z', i', p', fac', hi', hp'⟩
  dsimp only at h
  subst h
  obtain rfl := Subsingleton.elim i i'
  obtain rfl := Subsingleton.elim p p'
  rfl

/-- **Hovey's Reedy structure on the span category**: `deg C = 0`, `deg A = 1`, `deg B = 2`
(objects `right`, `zero`, `left`), with `A → C` inverse and `A → B` direct. -/
def spanReedy : ReedyStructure spanW₁ spanW₂ ℕ where
  deg := spanDeg
  lt₁ f hf hf' := lt_of_le_of_ne hf ((spanHom_cases f).resolve_left hf').symm
  lt₂ f hf hf' := lt_of_le_of_ne hf ((spanHom_cases f).resolve_left hf')
  nonempty_unique {X Y} f := by
    have := spanFac_subsingleton f
    by_cases h : spanDeg Y ≤ spanDeg X
    · exact ⟨uniqueOfSubsingleton ⟨Y, f, 𝟙 Y, Category.comp_id f, h, le_refl _⟩⟩
    · exact ⟨uniqueOfSubsingleton
        ⟨X, 𝟙 X, f, Category.id_comp f, le_refl (spanDeg X), le_of_not_ge h⟩⟩

lemma spanMatch_isEmpty (j : WalkingPair) : IsEmpty (MatchObj spanW₁ (some j : WalkingSpan)) := by
  constructor
  rintro ⟨t, hom, inv, ne⟩
  rcases t with _ | t
  · change WidePushoutShape.Hom _ _ at hom; cases hom
  · obtain rfl : j = t := by
      by_contra hjt
      change WidePushoutShape.Hom _ _ at hom
      cases hom
      exact hjt rfl
    exact ne (by rw [Subsingleton.elim hom (𝟙 _)]; exact MorphismProperty.ofHoms.mk _)

/-- The object `A → C` of the matching index at `A`. -/
def spanMatchBot : MatchObj spanW₁ WalkingSpan.zero :=
  ⟨WalkingSpan.right, WalkingSpan.Hom.snd, (by decide : spanDeg WalkingSpan.right ≤ spanDeg
    WalkingSpan.zero), fun h => by have := obj_eq_of_identities h; cases this⟩

/-- Every object of the matching index at `A` is `A → C`. -/
def spanMatchHom (b : MatchObj spanW₁ WalkingSpan.zero) : spanMatchBot ⟶ b := by
  rcases b with ⟨t, hom, inv, ne⟩
  rcases t with _ | _ | _
  · exact False.elim (ne (by rw [Subsingleton.elim hom (𝟙 _)]; exact MorphismProperty.ofHoms.mk _))
  · exact False.elim (by change spanDeg WalkingSpan.left ≤ spanDeg WalkingSpan.zero at inv
                         simp [spanDeg] at inv)
  · exact ⟨𝟙 _, le_refl _, Subsingleton.elim _ _⟩

/-- `A → C` is initial in the matching index at `A`. -/
def isInitialSpanMatchBot : IsInitial spanMatchBot :=
  IsInitial.ofUniqueHom spanMatchHom fun _ _ => MatchObj.hom_ext (Subsingleton.elim _ _)

/-- Constant diagrams of fibrations are Reedy fibrant for Hovey's span structure. -/
lemma constReedyFibrant_span : ConstReedyFibrant.{0, u} spanReedy := by
  intro A B p hp x
  rcases x with _ | j
  · exact fibration_relMatch_const_of_isInitial spanReedy _ _ isInitialSpanMatchBot p
  · exact fibration_relMatch_const_of_isEmpty spanReedy _ (spanMatch_isEmpty j) p hp

lemma spanLatch_isEmpty_zero : IsEmpty (LatchObj spanW₂ WalkingSpan.zero) := by
  constructor
  rintro ⟨s, hom, dir, ne⟩
  rcases s with _ | s
  · exact ne (by rw [Subsingleton.elim hom (𝟙 _)]; exact MorphismProperty.ofHoms.mk _)
  · change WidePushoutShape.Hom _ _ at hom; cases hom

lemma spanLatch_isEmpty_right : IsEmpty (LatchObj spanW₂ WalkingSpan.right) := by
  constructor
  rintro ⟨s, hom, dir, ne⟩
  rcases s with _ | _ | _
  · change spanDeg WalkingSpan.zero ≤ spanDeg WalkingSpan.right at dir
    simp [spanDeg] at dir
  · change WidePushoutShape.Hom _ _ at hom; cases hom
  · exact ne (by rw [Subsingleton.elim hom (𝟙 _)]; exact MorphismProperty.ofHoms.mk _)

/-- The object `A → B` of the latching index at `B`. -/
def spanLatchTop : LatchObj spanW₂ WalkingSpan.left :=
  ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, (by decide : spanDeg WalkingSpan.zero ≤ spanDeg
    WalkingSpan.left), fun h => by have := obj_eq_of_identities h; cases this⟩

/-- Every object of the latching index at `B` is `A → B`. -/
def spanLatchHom (a : LatchObj spanW₂ WalkingSpan.left) : a ⟶ spanLatchTop := by
  rcases a with ⟨s, hom, dir, ne⟩
  rcases s with _ | _ | _
  · exact ⟨𝟙 _, le_refl _, Subsingleton.elim _ _⟩
  · exact False.elim (ne (by rw [Subsingleton.elim hom (𝟙 _)]; exact MorphismProperty.ofHoms.mk _))
  · exact False.elim (by change WidePushoutShape.Hom _ _ at hom; cases hom)

/-- `A → B` is terminal in the latching index at `B`. -/
def isTerminalSpanLatchTop : IsTerminal spanLatchTop :=
  IsTerminal.ofUniqueHom spanLatchHom fun _ _ => LatchObj.hom_ext (Subsingleton.elim _ _)

/-- A span `C ← A → B` with `A → B` mono is Reedy cofibrant for Hovey's structure. -/
lemma mono_latchMap_span (F : WalkingSpan ⥤ SSet.{u}) [Mono (F.map WalkingSpan.Hom.fst)]
    (x : WalkingSpan) : Mono (latchMap spanReedy F x) := by
  rcases x with _ | _ | _
  · exact mono_latchMap_of_isEmpty _ F _ spanLatch_isEmpty_zero
  · exact mono_latchMap_of_isTerminal _ F _ spanLatchTop isTerminalSpanLatchTop
      (inferInstanceAs (Mono (F.map WalkingSpan.Hom.fst)))
  · exact mono_latchMap_of_isEmpty _ F _ spanLatch_isEmpty_right

/-- **Gluing lemma, colimit form.** -/
theorem isWeakEquivalence_colimMap_span {F G : WalkingSpan ⥤ SSet.{u}}
    [Mono (F.map WalkingSpan.Hom.fst)] [Mono (G.map WalkingSpan.Hom.fst)] (f : F ⟶ G)
    (hf : ∀ x, SSetW.IsWeakEquivalence (f.app x)) : SSetW.IsWeakEquivalence (colimMap f) := by
  let F' : ReedyDiagram spanReedy SSet.{u} := F
  let G' : ReedyDiagram spanReedy SSet.{u} := G
  have : IsCofibrant F' := isCofibrant_of_mono_latchMap spanReedy F' (mono_latchMap_span F)
  have : IsCofibrant G' := isCofibrant_of_mono_latchMap spanReedy G' (mono_latchMap_span G)
  exact isWeakEquivalence_colimMap constReedyFibrant_span (F := F') (G := G') f hf

/-- **Gluing lemma** (clause (a)). Given pushout squares `P = B ⊔_A C`, `P' = B' ⊔_{A'} C'` with
`i : A → B`, `i' : A' → B'` monomorphisms, and weak equivalences `a, b, c` forming a map of spans,
the induced map `φ : P → P'` is a weak equivalence. -/
theorem isWeakEquivalence_of_isPushout {A B C P A' B' C' P' : SSet.{u}}
    {i : A ⟶ B} {j : A ⟶ C} {u : B ⟶ P} {v : C ⟶ P} (h : IsPushout i j u v)
    {i' : A' ⟶ B'} {j' : A' ⟶ C'} {u' : B' ⟶ P'} {v' : C' ⟶ P'} (h' : IsPushout i' j' u' v')
    [Mono i] [Mono i'] (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (φ : P ⟶ P')
    (hab : i ≫ b = a ≫ i') (hac : j ≫ c = a ≫ j') (hu : u ≫ φ = b ≫ u') (hv : v ≫ φ = c ≫ v')
    (ha : SSetW.IsWeakEquivalence a) (hb : SSetW.IsWeakEquivalence b)
    (hc : SSetW.IsWeakEquivalence c) : SSetW.IsWeakEquivalence φ := by
  let α : span i j ⟶ span i' j' := spanHomMk a b c hab hac
  have : Mono ((span i j).map WalkingSpan.Hom.fst) := inferInstanceAs (Mono i)
  have : Mono ((span i' j').map WalkingSpan.Hom.fst) := inferInstanceAs (Mono i')
  have hα : SSetW.IsWeakEquivalence (colimMap α) := by
    refine isWeakEquivalence_colimMap_span α fun x => ?_
    rcases x with _ | _ | _
    exacts [ha, hb, hc]
  let e : colimit (span i j) ≅ P := colimit.isoColimitCocone ⟨_, h.isColimit⟩
  let e' : colimit (span i' j') ≅ P' := colimit.isoColimitCocone ⟨_, h'.isColimit⟩
  have hφ : φ = e.inv ≫ colimMap α ≫ e'.hom := by
    refine h.hom_ext ?_ ?_
    · rw [hu]
      have h1 : u ≫ e.inv = colimit.ι (span i j) WalkingSpan.left :=
        colimit.isoColimitCocone_ι_inv ⟨_, h.isColimit⟩ WalkingSpan.left
      have h2 : colimit.ι (span i' j') WalkingSpan.left ≫ e'.hom = u' :=
        colimit.isoColimitCocone_ι_hom ⟨_, h'.isColimit⟩ WalkingSpan.left
      rw [reassoc_of% h1, ι_colimMap_assoc, h2]
      rfl
    · rw [hv]
      have h1 : v ≫ e.inv = colimit.ι (span i j) WalkingSpan.right :=
        colimit.isoColimitCocone_ι_inv ⟨_, h.isColimit⟩ WalkingSpan.right
      have h2 : colimit.ι (span i' j') WalkingSpan.right ≫ e'.hom = v' :=
        colimit.isoColimitCocone_ι_hom ⟨_, h'.isColimit⟩ WalkingSpan.right
      rw [reassoc_of% h1, ι_colimMap_assoc, h2]
      rfl
  rw [hφ]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (hα.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- **Gluing lemma**, with the other leg monomorphic. -/
theorem isWeakEquivalence_of_isPushout' {A B C P A' B' C' P' : SSet.{u}}
    {i : A ⟶ B} {j : A ⟶ C} {u : B ⟶ P} {v : C ⟶ P} (h : IsPushout i j u v)
    {i' : A' ⟶ B'} {j' : A' ⟶ C'} {u' : B' ⟶ P'} {v' : C' ⟶ P'} (h' : IsPushout i' j' u' v')
    [Mono j] [Mono j'] (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (φ : P ⟶ P')
    (hab : i ≫ b = a ≫ i') (hac : j ≫ c = a ≫ j') (hu : u ≫ φ = b ≫ u') (hv : v ≫ φ = c ≫ v')
    (ha : SSetW.IsWeakEquivalence a) (hb : SSetW.IsWeakEquivalence b)
    (hc : SSetW.IsWeakEquivalence c) : SSetW.IsWeakEquivalence φ :=
  isWeakEquivalence_of_isPushout h.flip h'.flip a c b φ hac hab hv hu ha hc hb

/-- **Gluing lemma, chosen pushouts.** -/
theorem isWeakEquivalence_pushoutMap {A B C A' B' C' : SSet.{u}} (i : A ⟶ B) (j : A ⟶ C)
    (i' : A' ⟶ B') (j' : A' ⟶ C') [Mono i] [Mono i'] (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (hab : i ≫ b = a ≫ i') (hac : j ≫ c = a ≫ j') (ha : SSetW.IsWeakEquivalence a)
    (hb : SSetW.IsWeakEquivalence b) (hc : SSetW.IsWeakEquivalence c) :
    SSetW.IsWeakEquivalence (pushout.map i j i' j' b c a hab hac) :=
  isWeakEquivalence_of_isPushout (IsPushout.of_hasPushout i j) (IsPushout.of_hasPushout i' j')
    a b c _ hab hac (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) ha hb hc

/-- **Left properness**: the cobase change of a weak equivalence along a monomorphism is a weak
equivalence. -/
theorem isWeakEquivalence_of_isPushout_of_mono {A B C P : SSet.{u}} {i : A ⟶ B} {j : A ⟶ C}
    {u : B ⟶ P} {v : C ⟶ P} (h : IsPushout i j u v) [Mono i] (hj : SSetW.IsWeakEquivalence j) :
    SSetW.IsWeakEquivalence u := by
  have h' : IsPushout i (𝟙 A) (𝟙 B) i := IsPushout.of_vert_isIso ⟨by simp⟩
  exact isWeakEquivalence_of_isPushout h' h (𝟙 A) (𝟙 B) j u (by simp) (by simp) (by simp)
    h.w (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _) hj

end Span

end StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
