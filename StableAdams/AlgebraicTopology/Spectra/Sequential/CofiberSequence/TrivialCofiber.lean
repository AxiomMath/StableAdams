module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cofibre of a stable weak monomorphism is stably trivial

For an actual pushout square `A → B` (levelwise mono, a stable weak equivalence), `A → C` with `C`
stably trivial, `D = B ⊔_A C`:

* **`cofiber_subsingleton`**: every sequential stable group of `D` is trivial (Mayer–Vietoris
  exactness: `δ x` is killed by `φ = (fi_*, -fg_*)`, hence `δ x = 0` as `fi_*` is injective; so `x = ψ(y, z)`
  with `z = 0` and `y = fi_* w`, i.e. `(y, z) = φ w` and `x = ψ (φ w) = 0`);
* `cofiber_isZero`: the same as `IsZero`;
With a cone `A → CA` that is a levelwise mono and stable weak equivalence onto a stably trivial
object, this yields the stable triviality of cofibres used for suspension reflection.
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SeqCofTrivial

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} {fi : A ⟶ B} {fg : A ⟶ C} {fi' : C ⟶ D} {fg' : B ⟶ D}
  [∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (hP : IsPushout fg fi fi' fg')

include hP in
/-- **The cofibre of a stable weak monomorphism along a stably trivial map is stably trivial.** -/
theorem cofiber_subsingleton (hfi : IsStableWeakEquivalence fi)
    (hC : ∀ p, Subsingleton (ToType (C.stableHomotopyGroup p))) (q : ℤ) :
    Subsingleton (ToType (D.stableHomotopyGroup q)) := by
  have bij : ∀ r, Function.Bijective (stableHomotopyGroupMap fi r) := fun r =>
    (ConcreteCategory.isIso_iff_bijective _).1 (hfi r)
  obtain ⟨E1, E2, E3, -, -⟩ := sequentialStablePushoutMayerVietoris hP q
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : phiSeq fi fg (q - 1) (deltaP hP q x) = 0 := (E3 _).2 ⟨x, rfl⟩
  have h2 : deltaP hP q x = 0 := by
    have h3 : (phiSeq fi fg (q - 1) (deltaP hP q x)).1 = 0 := by rw [h1]; rfl
    have h4 : stableHomotopyGroupMap fi (q - 1) (deltaP hP q x) = stableHomotopyGroupMap fi (q - 1) 0 := by
      rw [map_zero]; exact h3
    exact (bij (q - 1)).1 h4
  obtain ⟨⟨y, z⟩, rfl⟩ := (E2 x).1 h2
  obtain ⟨w, rfl⟩ := (bij q).2 y
  have e : ((stableHomotopyGroupMap fi q w, z) : ToType (B.stableHomotopyGroup q) × ToType (C.stableHomotopyGroup q)) =
      phiSeq fi fg q w := Prod.ext rfl (Subsingleton.elim _ _)
  rw [e]
  exact (E1 _).2 ⟨w, rfl⟩

include hP in
/-- The cofibre is a zero object of every stable degree. -/
theorem cofiber_isZero (hfi : IsStableWeakEquivalence fi)
    (hC : ∀ p, Subsingleton (ToType (C.stableHomotopyGroup p))) (q : ℤ) :
    IsZero (D.stableHomotopyGroup q) := by
  have := cofiber_subsingleton hP hfi hC q
  exact AddCommGrpCat.isZero_of_subsingleton _

end StableAdams.ConnectiveComplexKTheory.SymStab.SeqCofTrivial
