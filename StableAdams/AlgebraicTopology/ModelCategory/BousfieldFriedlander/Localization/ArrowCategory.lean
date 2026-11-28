module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The model structure on the arrow category

For the classes of
`PuncturedCellRetraction.FiniteArrow C` (componentwise weak equivalences and
fibrations; cofibrations `(a₀, a₁)` with `a₀` and the relative latching map
`A₁ ⊔_{A₀} B₀ ⟶ B₁` old cofibrations):

* `modelCategory`: these classes form a model category (only the finite limits and colimits of
  `C` are used; no completeness hypothesis);
* `FiniteArrow C` has finite limits and colimits (`finiteArrow_hasFiniteLimits`,
  `finiteArrow_hasFiniteColimits`), and the source and target functors of an arrow category
  preserve limits (`preservesLimitsOfShape_leftFunc`, `preservesLimitsOfShape_rightFunc`);
* `hasFactorization_cof_trivFib`, `hasFactorization_trivCof_fib`: the two factorizations;
* `isLeftProper`, `isRightProper`: if `C` is (left/right) proper, so is the arrow model.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.ArrowModel

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-! ### Componentwise finite limits and colimits -/

section Limits

variable {D : Type u} [Category.{v} D] {J : Type*} [Category J]

instance preservesLimitsOfShape_leftFunc [HasLimitsOfShape J D] :
    PreservesLimitsOfShape J (Arrow.leftFunc : Arrow D ⥤ D) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit (F := F) (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)

instance preservesLimitsOfShape_rightFunc [HasLimitsOfShape J D] :
    PreservesLimitsOfShape J (Arrow.rightFunc : Arrow D ⥤ D) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit (F := F) (limit.isLimit _) (limit.isLimit _))
      (limit.isLimit _)

end Limits

theorem finiteArrow_hasFiniteLimits : HasFiniteLimits (FiniteArrow C) :=
  inferInstanceAs (HasFiniteLimits (Arrow C))

theorem finiteArrow_hasFiniteColimits : HasFiniteColimits (FiniteArrow C) :=
  inferInstanceAs (HasFiniteColimits (Arrow C))

/-! ### Old classes: cobase change -/

lemma cofibrations_cobaseChange : (cofibrations C).IsStableUnderCobaseChange := by
  rw [← llp_eq_of_wfs (cofibrations C) (trivialFibrations C)]; infer_instance

lemma trivialCofibrations_cobaseChange : (trivialCofibrations C).IsStableUnderCobaseChange := by
  rw [← llp_eq_of_wfs (trivialCofibrations C) (fibrations C)]; infer_instance

/-! ### The classes on `Arrow C` -/

section Latch

/-- The relative latching map `A₁ ⊔_{A₀} B₀ ⟶ B₁` (on `Arrow C`). -/
noncomputable def latch {i j : Arrow C} (φ : i ⟶ j) : pushout i.hom φ.left ⟶ j.right :=
  pushout.desc φ.right j.hom φ.w.symm

/-- Componentwise weak equivalences. -/
def weA : MorphismProperty (Arrow C) := fun _ _ φ =>
  weakEquivalences C φ.left ∧ weakEquivalences C φ.right

/-- Componentwise fibrations. -/
def fibA : MorphismProperty (Arrow C) := fun _ _ φ =>
  fibrations C φ.left ∧ fibrations C φ.right

/-- Cofibrations: `a₀` and the latching map are cofibrations. -/
def cofA : MorphismProperty (Arrow C) := fun _ _ φ =>
  cofibrations C φ.left ∧ cofibrations C (latch φ)

lemma weakEquivalences_eq : (weakEquivalences (FiniteArrow C) : MorphismProperty (Arrow C)) =
    weA := rfl
lemma fibrations_eq : (fibrations (FiniteArrow C) : MorphismProperty (Arrow C)) = fibA := rfl
lemma cofibrations_eq : (cofibrations (FiniteArrow C) : MorphismProperty (Arrow C)) = cofA := rfl

variable {i j : Arrow C} (φ : i ⟶ j)

@[reassoc (attr := simp)]
lemma inl_latch : pushout.inl i.hom φ.left ≫ latch φ = φ.right :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_latch : pushout.inr i.hom φ.left ≫ latch φ = j.hom :=
  pushout.inr_desc _ _ _

lemma isPushout_inl : IsPushout i.hom φ.left (pushout.inl i.hom φ.left) (pushout.inr i.hom φ.left) :=
  IsPushout.of_hasPushout _ _

/-- The right component of an arrow cofibration is a cofibration. -/
lemma cof_right (h : cofA φ) : cofibrations C φ.right := by
  have := cofibrations_cobaseChange (C := C)
  have hinl : cofibrations C (pushout.inl i.hom φ.left) :=
    MorphismProperty.of_isPushout (isPushout_inl φ) h.1
  rw [← inl_latch]
  exact (cofibrations C).comp_mem _ _ hinl h.2

/-- An arrow cofibration is componentwise weak iff `a₀` and the latching map are old trivial
cofibrations. -/
lemma mem_trivCof_iff : (cofA ⊓ weA) φ ↔
    trivialCofibrations C φ.left ∧ trivialCofibrations C (latch φ) := by
  have := trivialCofibrations_cobaseChange (C := C)
  constructor
  · rintro ⟨⟨h₀, h₁⟩, ⟨w₀, w₁⟩⟩
    have hinl : trivialCofibrations C (pushout.inl i.hom φ.left) :=
      MorphismProperty.of_isPushout (isPushout_inl φ) ⟨h₀, w₀⟩
    refine ⟨⟨h₀, w₀⟩, ⟨h₁, ?_⟩⟩
    refine (weakEquivalences C).of_precomp _ _ hinl.2 ?_
    rw [inl_latch]; exact w₁
  · rintro ⟨⟨h₀, w₀⟩, ⟨h₁, w₁⟩⟩
    have hinl : trivialCofibrations C (pushout.inl i.hom φ.left) :=
      MorphismProperty.of_isPushout (isPushout_inl φ) ⟨h₀, w₀⟩
    refine ⟨⟨h₀, h₁⟩, ⟨w₀, ?_⟩⟩
    rw [← inl_latch]
    exact (weakEquivalences C).comp_mem _ _ hinl.2 w₁

lemma mem_trivFib_iff : (fibA ⊓ weA) φ ↔
    trivialFibrations C φ.left ∧ trivialFibrations C φ.right :=
  ⟨fun ⟨⟨f₀, f₁⟩, ⟨w₀, w₁⟩⟩ => ⟨⟨f₀, w₀⟩, ⟨f₁, w₁⟩⟩,
    fun ⟨⟨f₀, w₀⟩, ⟨f₁, w₁⟩⟩ => ⟨⟨f₀, f₁⟩, ⟨w₀, w₁⟩⟩⟩

end Latch

/-! ### Lifting -/

section Lifting

/-- The generic arrow lift: lift in component zero, then lift the latching map. -/
lemma hasLiftingProperty_of {i j x y : Arrow C} (φ : i ⟶ j) (ψ : x ⟶ y)
    (h₀ : HasLiftingProperty φ.left ψ.left) (h₁ : HasLiftingProperty (latch φ) ψ.right) :
    HasLiftingProperty φ ψ := by
  refine ⟨fun {t b} sq => ?_⟩
  have sq₀ : CommSq t.left φ.left ψ.left b.left :=
    ⟨by simpa using congrArg CommaMorphism.left sq.w⟩
  have w₁ : t.right ≫ ψ.right = φ.right ≫ b.right := by
    simpa using congrArg CommaMorphism.right sq.w
  let l₀ := sq₀.lift
  have hl₀₁ : φ.left ≫ l₀ = t.left := sq₀.fac_left
  have hl₀₂ : l₀ ≫ ψ.left = b.left := sq₀.fac_right
  let g : pushout i.hom φ.left ⟶ x.right :=
    pushout.desc t.right (l₀ ≫ x.hom) (by
      rw [← Category.assoc, hl₀₁]; exact (t.w).symm)
  have sq₁ : CommSq g (latch φ) ψ.right b.right := ⟨by
    apply pushout.hom_ext
    · simp only [g, pushout.inl_desc_assoc, inl_latch_assoc]; exact w₁
    · simp only [g, pushout.inr_desc_assoc, inr_latch_assoc, Category.assoc]
      rw [← ψ.w, ← Category.assoc, hl₀₂]
      exact b.w⟩
  let l₁ := sq₁.lift
  have hl₁₁ : latch φ ≫ l₁ = g := sq₁.fac_left
  have hl₁₂ : l₁ ≫ ψ.right = b.right := sq₁.fac_right
  have hw : l₀ ≫ x.hom = j.hom ≫ l₁ := by
    rw [← inr_latch φ, Category.assoc, hl₁₁]; exact (pushout.inr_desc _ _ _).symm
  have hr : φ.right ≫ l₁ = t.right := by
    rw [← inl_latch φ, Category.assoc, hl₁₁]; exact pushout.inl_desc _ _ _
  refine ⟨⟨⟨Arrow.homMk l₀ l₁ hw, ?_, ?_⟩⟩⟩
  · ext
    · exact hl₀₁
    · exact hr
  · ext
    · exact hl₀₂
    · exact hl₁₂

lemma lift_trivCof_fib {i j x y : Arrow C} (φ : i ⟶ j) (ψ : x ⟶ y)
    (hφ : (cofA ⊓ weA) φ) (hψ : fibA ψ) : HasLiftingProperty φ ψ := by
  obtain ⟨h₀, h₁⟩ := (mem_trivCof_iff φ).1 hφ
  exact hasLiftingProperty_of φ ψ
    (hasLiftingProperty_of_wfs _ _ h₀ hψ.1) (hasLiftingProperty_of_wfs _ _ h₁ hψ.2)

lemma lift_cof_trivFib {i j x y : Arrow C} (φ : i ⟶ j) (ψ : x ⟶ y)
    (hφ : cofA φ) (hψ : (fibA ⊓ weA) ψ) : HasLiftingProperty φ ψ := by
  obtain ⟨h₀, h₁⟩ := (mem_trivFib_iff ψ).1 hψ
  exact hasLiftingProperty_of φ ψ
    (hasLiftingProperty_of_wfs _ _ hφ.1 h₀) (hasLiftingProperty_of_wfs _ _ hφ.2 h₁)

end Lifting

/-! ### Factorization -/

section Factorization

variable (W₁ W₂ : MorphismProperty C) [HasFactorization W₁ W₂]

/-- The two-degree factorization of an arrow map `φ`: factor `φ.left = c ∘ a`, then factor
`A₁ ⊔_{A₀} Z₀ ⟶ B₁` as `e ∘ d`. -/
structure TwoStep {i j : Arrow C} (φ : i ⟶ j) where
  F₀ : MapFactorizationData W₁ W₂ φ.left
  F₁ : MapFactorizationData W₁ W₂
    (pushout.desc φ.right (F₀.p ≫ j.hom) (by rw [← Category.assoc, F₀.fac]; exact φ.w.symm) :
      pushout i.hom F₀.i ⟶ j.right)

variable {W₁ W₂}

noncomputable def twoStep {i j : Arrow C} (φ : i ⟶ j) : TwoStep W₁ W₂ φ :=
  let F₀ := factorizationData W₁ W₂ φ.left
  ⟨F₀, factorizationData W₁ W₂ _⟩

namespace TwoStep

variable {i j : Arrow C} {φ : i ⟶ j} (T : TwoStep W₁ W₂ φ)

/-- The middle arrow `Z₀ ⟶ Z₁`. -/
noncomputable abbrev mid : Arrow C := Arrow.mk (pushout.inr i.hom T.F₀.i ≫ T.F₁.i)

/-- The first map `(a, d ∘ inl)`. -/
noncomputable abbrev α : i ⟶ T.mid where
  left := T.F₀.i
  right := pushout.inl i.hom T.F₀.i ≫ T.F₁.i
  w := by
    show T.F₀.i ≫ (pushout.inr _ _ ≫ T.F₁.i) = i.hom ≫ (pushout.inl _ _ ≫ T.F₁.i)
    rw [pushout.condition_assoc]

/-- The second map `(c, e)`. -/
noncomputable abbrev β : T.mid ⟶ j where
  left := T.F₀.p
  right := T.F₁.p
  w := by
    show T.F₀.p ≫ j.hom = (pushout.inr _ _ ≫ T.F₁.i) ≫ T.F₁.p
    rw [Category.assoc, T.F₁.fac, pushout.inr_desc]

lemma fac : T.α ≫ T.β = φ := by
  ext
  · exact T.F₀.fac
  · change (pushout.inl i.hom T.F₀.i ≫ T.F₁.i) ≫ T.F₁.p = φ.right
    rw [Category.assoc, T.F₁.fac, pushout.inl_desc]

lemma latch_α : latch T.α = T.F₁.i := by
  apply pushout.hom_ext
  · rw [inl_latch]
  · rw [inr_latch]; rfl

end TwoStep

end Factorization

theorem hasFactorization_cof_trivFib : HasFactorization (cofA (C := C)) (fibA ⊓ weA) where
  nonempty_mapFactorizationData {i j} φ := by
    let T := twoStep (W₁ := cofibrations C) (W₂ := trivialFibrations C) φ
    refine ⟨⟨T.mid, T.α, T.β, T.fac, ⟨T.F₀.hi, ?_⟩, (mem_trivFib_iff _).2 ⟨T.F₀.hp, T.F₁.hp⟩⟩⟩
    rw [TwoStep.latch_α]; exact T.F₁.hi

theorem hasFactorization_trivCof_fib : HasFactorization (cofA (C := C) ⊓ weA) fibA where
  nonempty_mapFactorizationData {i j} φ := by
    let T := twoStep (W₁ := trivialCofibrations C) (W₂ := fibrations C) φ
    refine ⟨⟨T.mid, T.α, T.β, T.fac, (mem_trivCof_iff _).2 ⟨T.F₀.hi, ?_⟩, ⟨T.F₀.hp, T.F₁.hp⟩⟩⟩
    rw [TwoStep.latch_α]; exact T.F₁.hi

/-! ### Retracts -/

section Retracts

/-- The map of latching objects induced by a map of arrow maps. -/
noncomputable def latchMap {i j i' j' : Arrow C} {φ : i ⟶ j} {φ' : i' ⟶ j'}
    (u : CategoryTheory.Arrow.mk φ ⟶ CategoryTheory.Arrow.mk φ') :
    pushout i.hom φ.left ⟶ pushout i'.hom φ'.left :=
  pushout.desc (u.left.right ≫ pushout.inl _ _) (u.right.left ≫ pushout.inr _ _) (by
    have h₁ : u.left.left ≫ i'.hom = i.hom ≫ u.left.right := u.left.w
    have h₂ : u.left.left ≫ φ'.left = φ.left ≫ u.right.left := by
      have := congrArg (fun f => Arrow.leftFunc.map f) u.w
      simp only [Functor.map_comp] at this
      exact this
    rw [← Category.assoc, ← h₁, ← Category.assoc, ← h₂, Category.assoc, Category.assoc,
      pushout.condition])

@[reassoc (attr := simp)]
lemma inl_latchMap {i j i' j' : Arrow C} {φ : i ⟶ j} {φ' : i' ⟶ j'}
    (u : CategoryTheory.Arrow.mk φ ⟶ CategoryTheory.Arrow.mk φ') :
    pushout.inl _ _ ≫ latchMap u = u.left.right ≫ pushout.inl _ _ := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_latchMap {i j i' j' : Arrow C} {φ : i ⟶ j} {φ' : i' ⟶ j'}
    (u : CategoryTheory.Arrow.mk φ ⟶ CategoryTheory.Arrow.mk φ') :
    pushout.inr _ _ ≫ latchMap u = u.right.left ≫ pushout.inr _ _ := pushout.inr_desc _ _ _

lemma latchMap_latch {i j i' j' : Arrow C} {φ : i ⟶ j} {φ' : i' ⟶ j'}
    (u : CategoryTheory.Arrow.mk φ ⟶ CategoryTheory.Arrow.mk φ') :
    latchMap u ≫ latch φ' = latch φ ≫ u.right.right := by
  have h₃ : u.left.right ≫ φ'.right = φ.right ≫ u.right.right := by
    have := congrArg (fun f => Arrow.rightFunc.map f) u.w
    simp only [Functor.map_comp] at this
    exact this
  apply pushout.hom_ext
  · rw [inl_latchMap_assoc, inl_latch, inl_latch_assoc]; exact h₃
  · rw [inr_latchMap_assoc, inr_latch, inr_latch_assoc]; exact u.right.w

lemma comp_eq_id_components {X Y : Arrow (Arrow C)} (a : X ⟶ Y) (b : Y ⟶ X)
    (h : a ≫ b = 𝟙 X) :
    a.left.left ≫ b.left.left = 𝟙 _ ∧ a.left.right ≫ b.left.right = 𝟙 _ ∧
      a.right.left ≫ b.right.left = 𝟙 _ ∧ a.right.right ≫ b.right.right = 𝟙 _ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (fun f => (Arrow.leftFunc ⋙ Arrow.leftFunc).map f) h
    simp only [Functor.map_comp, Functor.map_id] at this; exact this
  · have := congrArg (fun f => (Arrow.leftFunc ⋙ Arrow.rightFunc).map f) h
    simp only [Functor.map_comp, Functor.map_id] at this; exact this
  · have := congrArg (fun f => (Arrow.rightFunc ⋙ Arrow.leftFunc).map f) h
    simp only [Functor.map_comp, Functor.map_id] at this; exact this
  · have := congrArg (fun f => (Arrow.rightFunc ⋙ Arrow.rightFunc).map f) h
    simp only [Functor.map_comp, Functor.map_id] at this; exact this

lemma cofA_isStableUnderRetracts : (cofA (C := C)).IsStableUnderRetracts where
  of_retract {i j i' j'} {φ φ'} R h := by
    refine ⟨(cofibrations C).of_retract (R.map Arrow.leftFunc) h.1, ?_⟩
    obtain ⟨_, e₂, e₃, e₄⟩ := comp_eq_id_components R.i R.r R.retract
    have e : latchMap R.i ≫ latchMap R.r = 𝟙 _ := by
      apply pushout.hom_ext
      · rw [inl_latchMap_assoc, inl_latchMap, ← Category.assoc, e₂]
        simp
      · rw [inr_latchMap_assoc, inr_latchMap, ← Category.assoc, e₃]
        simp
    let R' : RetractArrow (latch φ) (latch φ') :=
      { i := Arrow.homMk (latchMap R.i) R.i.right.right (latchMap_latch R.i)
        r := Arrow.homMk (latchMap R.r) R.r.right.right (latchMap_latch R.r)
        retract := by
          ext
          · exact e
          · exact e₄ }
    exact (cofibrations C).of_retract R' h.2

lemma weA_isStableUnderRetracts : (weA (C := C)).IsStableUnderRetracts where
  of_retract R h := ⟨(weakEquivalences C).of_retract (R.map Arrow.leftFunc) h.1,
    (weakEquivalences C).of_retract (R.map Arrow.rightFunc) h.2⟩

lemma fibA_isStableUnderRetracts : (fibA (C := C)).IsStableUnderRetracts where
  of_retract R h := ⟨(fibrations C).of_retract (R.map Arrow.leftFunc) h.1,
    (fibrations C).of_retract (R.map Arrow.rightFunc) h.2⟩

lemma inf_isStableUnderRetracts {D : Type*} [Category D] (P Q : MorphismProperty D)
    [P.IsStableUnderRetracts] [Q.IsStableUnderRetracts] : (P ⊓ Q).IsStableUnderRetracts where
  of_retract R h := ⟨P.of_retract R h.1, Q.of_retract R h.2⟩

end Retracts

/-! ### The model structure -/

section Model

attribute [local instance] cofA_isStableUnderRetracts weA_isStableUnderRetracts
  fibA_isStableUnderRetracts hasFactorization_cof_trivFib hasFactorization_trivCof_fib

lemma weA_twoOutOfThree : (weA (C := C)).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := ⟨(weakEquivalences C).comp_mem _ _ hf.1 hg.1,
    (weakEquivalences C).comp_mem _ _ hf.2 hg.2⟩
  of_postcomp f g hg hfg := ⟨(weakEquivalences C).of_postcomp f.left g.left hg.1 hfg.1,
    (weakEquivalences C).of_postcomp f.right g.right hg.2 hfg.2⟩
  of_precomp f g hf hfg := ⟨(weakEquivalences C).of_precomp f.left g.left hf.1 hfg.1,
    (weakEquivalences C).of_precomp f.right g.right hf.2 hfg.2⟩

lemma wfs_cof_trivFib : IsWeakFactorizationSystem (cofA (C := C)) (fibA ⊓ weA) := by
  have := inf_isStableUnderRetracts (fibA (C := C)) weA
  exact IsWeakFactorizationSystem.mk' _ _ fun φ ψ hφ hψ => lift_cof_trivFib φ ψ hφ hψ

lemma wfs_trivCof_fib : IsWeakFactorizationSystem (cofA (C := C) ⊓ weA) fibA := by
  have := inf_isStableUnderRetracts (cofA (C := C)) weA
  exact IsWeakFactorizationSystem.mk' _ _ fun φ ψ hφ hψ => lift_trivCof_fib φ ψ hφ hψ

/-- **The model structure on `Arr(C)`** with the classes of `FiniteArrow C`. -/
@[instance_reducible]
noncomputable def modelCategory : ModelCategory (FiniteArrow C) :=
  have : HasFiniteLimits (FiniteArrow C) := finiteArrow_hasFiniteLimits
  have : HasFiniteColimits (FiniteArrow C) := finiteArrow_hasFiniteColimits
  have : (weakEquivalences (FiniteArrow C)).HasTwoOutOfThreeProperty := weA_twoOutOfThree
  have : IsWeakFactorizationSystem (cofibrations (FiniteArrow C))
      (trivialFibrations (FiniteArrow C)) := wfs_cof_trivFib
  have : IsWeakFactorizationSystem (trivialCofibrations (FiniteArrow C))
      (fibrations (FiniteArrow C)) := wfs_trivCof_fib
  ModelCategory.mk' (FiniteArrow C)

end Model

/-! ### Components of a functorial factorization -/

section Functorial

variable {W₁ W₂ : MorphismProperty C} (F : FunctorialFactorizationData W₁ W₂)

namespace Fun

variable {i j : Arrow C} (φ : i ⟶ j)

/-- `a = F.i` on `φ.left`. -/
noncomputable abbrev a : i.left ⟶ F.Z.obj (CategoryTheory.Arrow.mk φ.left) := F.i.app (CategoryTheory.Arrow.mk φ.left)
/-- `c = F.p` on `φ.left`. -/
noncomputable abbrev c : F.Z.obj (CategoryTheory.Arrow.mk φ.left) ⟶ j.left := F.p.app (CategoryTheory.Arrow.mk φ.left)

variable {φ} {i' j' : Arrow C} {φ' : i' ⟶ j'}
  (u : CategoryTheory.Arrow.mk φ ⟶ CategoryTheory.Arrow.mk φ')

end Fun

end Functorial

/-! ### Properness -/

section Properness

lemma lp_helper [IsLeftProper C] {A B X P : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ P}
    {b : X ⟶ P} (h : IsPushout t l r b) (ht : weakEquivalences C t) (hl : cofibrations C l) :
    weakEquivalences C b := by
  have := (weakEquivalence_iff _).2 ht
  have := (cofibration_iff _).2 hl
  exact (weakEquivalence_iff _).1 (IsLeftProper.weakEquivalence_of_isPushout h)

lemma rp_helper [IsRightProper C] {P X Y B : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ B}
    {g : Y ⟶ B} (h : IsPullback fst snd f g) (hf : weakEquivalences C f) (hg : fibrations C g) :
    weakEquivalences C snd := by
  have := (weakEquivalence_iff _).2 hf
  have := (fibration_iff _).2 hg
  exact (weakEquivalence_iff _).1 (IsRightProper.weakEquivalence_of_isPullback h)

attribute [local instance] modelCategory

/-- If `C` is left proper, so is the arrow model: pushouts along arrow cofibrations are
componentwise pushouts along old cofibrations. -/
theorem isLeftProper [IsLeftProper C] : IsLeftProper (FiniteArrow C) where
  weakEquivalence_of_isPushout {A B X P t l r b} h ht hl := by
    rw [HomotopicalAlgebra.weakEquivalence_iff] at ht ⊢
    rw [HomotopicalAlgebra.cofibration_iff] at hl
    have h₀ : IsPushout t.left l.left r.left b.left := h.map (Arrow.leftFunc : Arrow C ⥤ C)
    have h₁ : IsPushout t.right l.right r.right b.right :=
      h.map (Arrow.rightFunc : Arrow C ⥤ C)
    exact ⟨lp_helper h₀ ht.1 hl.1, lp_helper h₁ ht.2 (cof_right (C := C) l hl)⟩

/-- If `C` is right proper, so is the arrow model: pullbacks along arrow fibrations are
componentwise pullbacks along old fibrations. -/
theorem isRightProper [IsRightProper C] : IsRightProper (FiniteArrow C) where
  weakEquivalence_of_isPullback {P X Y B fst snd f g} h hf hg := by
    rw [HomotopicalAlgebra.weakEquivalence_iff] at hf ⊢
    rw [HomotopicalAlgebra.fibration_iff] at hg
    have h₀ : IsPullback fst.left snd.left f.left g.left := h.map (Arrow.leftFunc : Arrow C ⥤ C)
    have h₁ : IsPullback fst.right snd.right f.right g.right :=
      h.map (Arrow.rightFunc : Arrow C ⥤ C)
    exact ⟨rp_helper h₀ hf.1 hg.1, rp_helper h₁ hf.2 hg.2⟩

end Properness

end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.ArrowModel
