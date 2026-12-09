module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Kernel
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullbacks of pointed linear objects

* `PtLin.Hom.φ_eq`: linear maps of pointed linear objects with the same linear components have the
  same cosimplicial maps;
* `PtLin.isPullback_of_linear`: a commuting square of linear maps whose linear components form a
  pullback of sets in every degree is a pullback square of the cosimplicial maps;
* `incV V`: the inclusion `(ω₀, 1) : V ⟶ Ω × V` at a vertex `ω₀` of `Ω`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness SSet
  SSet.modelCategoryQuillen

variable {R : Type u} [CommRing R]

namespace PtLin

variable {A B C D K : PtLin R}

/-- Linear maps with the same linear components have the same cosimplicial maps. -/
lemma Hom.φ_eq (g g' : Hom A B) (h : ∀ n p x, g.h.fL n p x = g'.h.fL n p x) : g.φ = g'.φ := by
  ext ⟨m⟩ p y
  change (g.φ.app ⦋m⦌).app p y = (g'.φ.app ⦋m⦌).app p y
  rw [← A.E_Einv m p y, ← g.h.E_fL, ← g'.h.E_fL, h]

/-- **A levelwise pullback of linear maps is a pullback.** -/
theorem isPullback_of_linear (a : Hom K A) (b : Hom K C) (g : Hom A D) (h : Hom C D)
    (hw : ∀ n p x, g.h.fL n p (a.h.fL n p x) = h.h.fL n p (b.h.fL n p x))
    (huniq : ∀ n p x x', a.h.fL n p x = a.h.fL n p x' → b.h.fL n p x = b.h.fL n p x' → x = x')
    (hex : ∀ n p x z, g.h.fL n p x = h.h.fL n p z → ∃ k, a.h.fL n p k = x ∧ b.h.fL n p k = z) :
    IsPullback a.φ b.φ g.φ h.φ := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  refine IsPullback.of_forall_isPullback_app fun p => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y hxy => ?_, fun s t hst => ?_⟩
  · ext y
    change (g.φ.app n).app p ((a.φ.app n).app p y) = (h.φ.app n).app p ((b.φ.app n).app p y)
    rw [← K.E_Einv n.len p y, ← a.h.E_fL, ← g.h.E_fL, ← b.h.E_fL, ← h.h.E_fL, hw]
  · have h1 : (a.φ.app n).app p x = (a.φ.app n).app p y := hxy.1
    have h2 : (b.φ.app n).app p x = (b.φ.app n).app p y := hxy.2
    rw [← K.E_Einv n.len p x, ← K.E_Einv n.len p y, ← a.h.E_fL, ← a.h.E_fL] at h1
    rw [← K.E_Einv n.len p x, ← K.E_Einv n.len p y, ← b.h.E_fL, ← b.h.E_fL] at h2
    have := huniq _ _ _ _ (A.L.E_injective _ _ h1) (C.L.E_injective _ _ h2)
    rw [← K.E_Einv n.len p x, ← K.E_Einv n.len p y, this]
  · have hst' : g.h.fL n.len p (A.Einv n.len p s) = h.h.fL n.len p (C.Einv n.len p t) := by
      apply D.L.E_injective
      rw [LinearHom.E_fL, LinearHom.E_fL, E_Einv, E_Einv]
      exact hst
    obtain ⟨k, hk1, hk2⟩ := hex _ _ _ _ hst'
    refine ⟨K.L.E n.len p k, ?_, ?_⟩
    · rw [← a.h.E_fL, hk1, E_Einv]
    · rw [← b.h.E_fL, hk2, E_Einv]

end PtLin

variable (Ω : SSet.{u}) (ω₀ : Ω _⦋0⦌)

variable {Ω ω₀}

/-! ### The inclusion `(ω₀, 1)` -/

/-- `(ω₀, 1) : V ⟶ Ω × V`. -/
abbrev incV (V : SSet.{u}) : V ⟶ Ω ⊗ V := lift (SSet.const ω₀) (𝟙 V)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
