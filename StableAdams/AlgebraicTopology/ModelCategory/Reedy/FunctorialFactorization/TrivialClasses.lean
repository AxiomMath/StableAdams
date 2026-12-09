


module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Lifting
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingSlice

@[expose] public section

/-!
# Trivial Reedy classes are detected by relative arrows

For a model category `C` with small (co)limits,
`f ∈ Cof_R ∩ W_R ↔ ∀ x, λ_x(f) ∈ Cof ∩ W` and `f ∈ Fib_R ∩ W_R ↔ ∀ x, μ_x(f) ∈ Fib ∩ W`.
No preservation of weak equivalences by latching colimits or matching limits is assumed: lower
trivial relative arrows make `L_x f` a trivial cofibration (and `M_x f` a trivial fibration) by
the direct-colimit lifting lemma on the latching (matching) index. Consequently both pairs
`(Cof_R, Fib_R ∩ W_R)` and `(Cof_R ∩ W_R, Fib_R)` have the lifting property.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

section Lifting

variable {F G : R ⥤ C} (f : F ⟶ G) (T : MorphismProperty C)

/-- If all lower relative latching maps lie in `ᵖT`, so does `L_x f`. -/
lemma latchFMap_mem_llp (x : R) (h : ∀ s, r.deg s < r.deg x → T.llp (relLatch r f s)) :
    T.llp (latchFMap r f x) := by
  intro A B p hp
  have key := hasLiftingProperty_colimMap (latchReedy r x) (fun _ _ _ hg => hg)
    (Functor.whiskerLeft (latchForget x) f) p (fun a => by
      have := h a.src a.deg_lt p hp
      exact hasLiftingProperty_relLatch_slice r a f p)
  exact key

/-- If all lower relative matching maps lie in `Tᵖ`, so does `M_x f`. -/
lemma matchFMap_mem_rlp (x : R) (h : ∀ s, r.deg s < r.deg x → T.rlp (relMatch r f s)) :
    T.rlp (matchFMap r f x) := by
  intro A B i hi
  have key := hasLiftingProperty_limMap (matchReedy r x) (fun _ _ _ hg => hg)
    (Functor.whiskerLeft (matchForget x) f) i (fun b => by
      have := h b.tgt b.deg_lt i hi
      exact hasLiftingProperty_relMatch_slice r b f i)
  exact key

lemma inl_mem_llp (x : R) (h : ∀ s, r.deg s < r.deg x → T.llp (relLatch r f s)) :
    T.llp (pushout.inl (latchMap r F x) (latchFMap r f x)) :=
  IsStableUnderCobaseChange.of_isPushout (IsPushout.of_hasPushout _ _) (latchFMap_mem_llp r f T x h)

lemma fst_mem_rlp (x : R) (h : ∀ s, r.deg s < r.deg x → T.rlp (relMatch r f s)) :
    T.rlp (pullback.fst (matchMap r G x) (matchFMap r f x)) :=
  IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (matchFMap_mem_rlp r f T x h)

end Lifting

variable [ModelCategory C]

variable {F G : R ⥤ C} (f : F ⟶ G)

lemma trivialCofibrations_eq_llp : trivialCofibrations C = (fibrations C).llp :=
  (llp_eq_of_wfs (trivialCofibrations C) (fibrations C)).symm

lemma trivialFibrations_eq_rlp : trivialFibrations C = (cofibrations C).rlp :=
  (rlp_eq_of_wfs (cofibrations C) (trivialFibrations C)).symm

lemma cofibrations_eq_llp : cofibrations C = (trivialFibrations C).llp :=
  (llp_eq_of_wfs (cofibrations C) (trivialFibrations C)).symm

lemma fibrations_eq_rlp : fibrations C = (trivialCofibrations C).rlp :=
  (rlp_eq_of_wfs (trivialCofibrations C) (fibrations C)).symm

lemma weq_app_of_relLatch (x : R) (h : ∀ s, r.deg s < r.deg x → trivialCofibrations C (relLatch r f s))
    (hx : weakEquivalences C (relLatch r f x)) : weakEquivalences C (f.app x) := by
  have hinl : trivialCofibrations C (pushout.inl (latchMap r F x) (latchFMap r f x)) := by
    rw [trivialCofibrations_eq_llp]
    exact inl_mem_llp r f _ x fun s hs => trivialCofibrations_eq_llp (C := C) ▸ h s hs
  rw [← inl_relLatch r f x]
  exact (weakEquivalences C).comp_mem _ _ hinl.2 hx

lemma weq_relLatch_of_app (x : R) (h : ∀ s, r.deg s < r.deg x → trivialCofibrations C (relLatch r f s))
    (hx : weakEquivalences C (f.app x)) : weakEquivalences C (relLatch r f x) := by
  have hinl : trivialCofibrations C (pushout.inl (latchMap r F x) (latchFMap r f x)) := by
    rw [trivialCofibrations_eq_llp]
    exact inl_mem_llp r f _ x fun s hs => trivialCofibrations_eq_llp (C := C) ▸ h s hs
  rw [← inl_relLatch r f x] at hx
  exact (weakEquivalences C).of_precomp _ _ hinl.2 hx

lemma weq_app_of_relMatch (x : R) (h : ∀ s, r.deg s < r.deg x → trivialFibrations C (relMatch r f s))
    (hx : weakEquivalences C (relMatch r f x)) : weakEquivalences C (f.app x) := by
  have hfst : trivialFibrations C (pullback.fst (matchMap r G x) (matchFMap r f x)) := by
    rw [trivialFibrations_eq_rlp]
    exact fst_mem_rlp r f _ x fun s hs => trivialFibrations_eq_rlp (C := C) ▸ h s hs
  rw [← relMatch_fst r f x]
  exact (weakEquivalences C).comp_mem _ _ hx hfst.2

lemma weq_relMatch_of_app (x : R) (h : ∀ s, r.deg s < r.deg x → trivialFibrations C (relMatch r f s))
    (hx : weakEquivalences C (f.app x)) : weakEquivalences C (relMatch r f x) := by
  have hfst : trivialFibrations C (pullback.fst (matchMap r G x) (matchFMap r f x)) := by
    rw [trivialFibrations_eq_rlp]
    exact fst_mem_rlp r f _ x fun s hs => trivialFibrations_eq_rlp (C := C) ▸ h s hs
  rw [← relMatch_fst r f x] at hx
  exact (weakEquivalences C).of_postcomp _ _ hfst.2 hx

omit [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C] [ModelCategory C] in
lemma deg_induction {P : R → Prop} (h : ∀ x, (∀ s, r.deg s < r.deg x → P s) → P x) (x : R) : P x := by
  suffices ∀ n x, r.deg x = n → P x from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact fun x hx => h x fun s hs => ih _ (hx ▸ hs) s rfl

/-- **Trivial Reedy cofibrations are detected by relative latching maps.** -/
theorem reedyTrivCof_iff :
    (reedyCof r C f ∧ reedyW C f) ↔ ∀ x, trivialCofibrations C (relLatch r f x) := by
  constructor
  · rintro ⟨hc, hw⟩
    exact deg_induction r fun x ih => ⟨hc x, weq_relLatch_of_app r f x ih (hw x)⟩
  · intro h
    exact ⟨fun x => (h x).1, fun x => weq_app_of_relLatch r f x (fun s _ => h s) (h x).2⟩

/-- **Trivial Reedy fibrations are detected by relative matching maps.** -/
theorem reedyTrivFib_iff :
    (reedyFib r C f ∧ reedyW C f) ↔ ∀ x, trivialFibrations C (relMatch r f x) := by
  constructor
  · rintro ⟨hc, hw⟩
    exact deg_induction r fun x ih => ⟨hc x, weq_relMatch_of_app r f x ih (hw x)⟩
  · intro h
    exact ⟨fun x => (h x).1, fun x => weq_app_of_relMatch r f x (fun s _ => h s) (h x).2⟩

/-- **Reedy lifting for the first model pair** `(Cof_R, Fib_R ∩ W_R)`. -/
theorem hasLiftingProperty_reedyCof_reedyTrivFib {E B : R ⥤ C} (i : F ⟶ G) (p : E ⟶ B)
    (hi : reedyCof r C i) (hp : reedyFib r C p ∧ reedyW C p) : HasLiftingProperty i p :=
  hasLiftingProperty_of_rel r i p fun x =>
    (trivialFibrations_eq_rlp (C := C) ▸ (reedyTrivFib_iff r p).1 hp x) _ (hi x)

/-- **Reedy lifting for the second model pair** `(Cof_R ∩ W_R, Fib_R)`. -/
theorem hasLiftingProperty_reedyTrivCof_reedyFib {E B : R ⥤ C} (i : F ⟶ G) (p : E ⟶ B)
    (hi : reedyCof r C i ∧ reedyW C i) (hp : reedyFib r C p) : HasLiftingProperty i p :=
  hasLiftingProperty_of_rel r i p fun x =>
    (trivialCofibrations_eq_llp (C := C) ▸ (reedyTrivCof_iff r i).1 hi x) _ (hp x)

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
