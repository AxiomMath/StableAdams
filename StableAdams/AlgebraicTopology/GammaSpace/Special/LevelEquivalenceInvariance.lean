module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness is invariant under levelwise weak equivalences

Finite powers `Xⁿ` of simplicial sets preserve weak equivalences (`isWeakEquivalence_powMap`), and
the Segal maps are natural; hence for a levelwise weak equivalence `φ : B ⟶ B'` of Γ-spaces,
`B` is special iff `B'` is.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

open SSetW PowerRealization

/-- The power map `Xⁿ → Yⁿ`. -/
def powMap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) : SSetPow X n ⟶ SSetPow Y n where
  app K := TypeCat.ofHom fun x i => f.app K (x i)
  naturality K L θ := by
    ext x
    funext i
    exact ConcreteCategory.congr_hom (f.naturality θ) (x i)

lemma powMap_powSuccIso {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    powMap f (n + 1) ≫ (powSuccIso Y n).hom = (powSuccIso X n).hom ≫ (f ⊗ₘ powMap f n) := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro x
  rfl

instance isIso_powMap_zero {X Y : SSet.{u}} (f : X ⟶ Y) : IsIso (powMap f 0) := by
  have : ∀ K, IsIso ((powMap f 0).app K) := fun K => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y _ => funext fun i => i.elim0, fun y => ⟨fun i => i.elim0, funext fun i => i.elim0⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Finite powers preserve weak equivalences. -/
theorem isWeakEquivalence_powMap {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    ∀ n, IsWeakEquivalence (powMap f n) := by
  intro n
  induction n with
  | zero => exact isWeakEquivalence_of_isIso _
  | succ n ih =>
    have h := (isWeakEquivalence_of_isIso (powSuccIso X n).hom).comp
      (isWeakEquivalence_tensorHom hf ih)
    rw [← powMap_powSuccIso] at h
    exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso _) h

namespace GammaSpace

variable {B B' : GammaSpace.{u}} (φ : B.obj ⟶ B'.obj)

/-- A map of Γ-spaces is a levelwise weak equivalence. -/
def IsLevelWeakEquivalence : Prop :=
  ∀ X : FinPt, IsWeakEquivalence (PtSSet.toSSet.map (φ.app X))

lemma segalMap_naturality (n : ℕ) :
    B.segalMap n ≫ powMap (PtSSet.toSSet.map (φ.app (FinPt.of 1))) n =
      PtSSet.toSSet.map (φ.app (FinPt.of n)) ≫ B'.segalMap n := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro x
  funext i
  exact congrArg (fun g => (g.app K).toFun x) (φ.naturality (FinPt.proj n i))

/-- **Specialness is invariant under levelwise weak equivalences.** -/
theorem isSpecial_iff_of_isLevelWeakEquivalence (hφ : IsLevelWeakEquivalence φ) :
    B.IsSpecial ↔ B'.IsSpecial := by
  constructor
  · intro hB n
    have h := (hB n).comp (isWeakEquivalence_powMap (hφ (FinPt.of 1)) n)
    rw [segalMap_naturality] at h
    exact IsWeakEquivalence.of_comp_right (hφ (FinPt.of n)) h
  · intro hB' n
    have h := (hφ (FinPt.of n)).comp (hB' n)
    rw [← segalMap_naturality] at h
    exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_powMap (hφ (FinPt.of 1)) n) h

end GammaSpace

end StableAdams.GammaSpaceHomotopyTheory
