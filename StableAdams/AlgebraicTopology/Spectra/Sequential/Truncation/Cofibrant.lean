module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Truncation.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Cofibrancy of truncations and level-mono transitions

For a strictly cofibrant sequential spectrum `X` (`0 ⟶ X` a strict cofibration):

* `mono_σ_of_isStrictCofibration`: every structure map `C ∧ X_n ⟶ X_{n+1}` is a monomorphism (the
  latching map of `0 ⟶ X` is the structure map up to the isomorphism `Σ ∧ ∗ ≅ ∗`);
* `mono_trunc_σ`: the structure maps of every truncation `X^[n]` are monomorphisms (those of `X` below `n`,
  identities above);
* **`isStrictCofibration_trunc`**: every truncation `X^[n]` is strictly cofibrant;
* **`mono_τ_f`**: every transition `X^[n] ⟶ X^[n+1]` is a level monomorphism;
* **`freeTrunc`**, **`isIso_freeTrunc_f`**: the free comparison `F̃_n X_n ⟶ X^[n]`
  (`seqFreeSpectrum`, by `desuspHomEquiv`) is an isomorphism in every level `≥ n`.
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Trunc

open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.SeqFree

/-- `Σ ∧ ∗ ⟶ ∗` is an isomorphism (local copy of the private HZ lemma, whose import closure is not in
this environment). -/
instance zeroσ_isIso (n : ℕ) : IsIso (Spectrum.zero.{0}.σ n) := by
  refine ⟨⟨PtSSet.fromPt _, ?_, PtSSet.toPt_ext _ |>.trans (PtSSet.toPt_ext _).symm⟩⟩
  refine NatTrans.ext <| funext fun K => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun c x => ?_
  have hx : x = ((PtSSet.pt.{0}).obj K).point := rfl
  subst hx
  exact (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_right (X := ptCircle.obj K) (Y := (Spectrum.zero.E n).obj K) c).symm

/-- `0 ⟶ E` is a strict cofibration when the structure maps of `E` are monomorphisms. -/
theorem isStrictCofibration_fromZero_of_mono (E : Spectrum.{0}) (h : ∀ n, Mono (E.σ n)) :
    Spectrum.IsStrictCofibration (Spectrum.fromZero E) := by
  refine ⟨(PtSSet.mono_iff_injective _).2 fun K a b _ => rfl, fun n => ?_⟩
  have hh := Spectrum.inr_latchingMap (Spectrum.fromZero E) n
  let ι : _ ⟶ Spectrum.latchingObj (Spectrum.fromZero E) n :=
    pushout.inr (Spectrum.zero.σ n) (PtSSet.smashMap (𝟙 ptCircle) ((Spectrum.fromZero E).f n))
  have hι : IsIso ι := CategoryTheory.Limits.pushout_inr_iso_of_left_iso _ _
  have e : Spectrum.latchingMap (Spectrum.fromZero E) n = inv ι ≫ E.σ n := by
    rw [← hh]; exact (IsIso.inv_hom_id_assoc ι _).symm
  have := h n
  rw [e]; exact mono_comp _ _

lemma mono_comp_eqToHom {A B C : PtSSet.{0}} (f : A ⟶ B) (hf : Mono f) (h : B = C) :
    Mono (f ≫ eqToHom h) := by
  subst h; simpa using hf

/-- Strict cofibrancy of `0 ⟶ X` makes every structure map a monomorphism. -/
theorem mono_σ_of_isStrictCofibration {X : Spectrum.{0}}
    (hX : Spectrum.IsStrictCofibration (Spectrum.fromZero X)) (n : ℕ) : Mono (X.σ n) := by
  have hh := Spectrum.inr_latchingMap (Spectrum.fromZero X) n
  have hI : IsIso (pushout.inr (Spectrum.zero.σ n) (PtSSet.smashMap (𝟙 ptCircle) ((Spectrum.fromZero X).f n))) :=
    CategoryTheory.Limits.pushout_inr_iso_of_left_iso _ _
  rw [← hh]
  exact @mono_comp _ _ _ _ _ _ inferInstance _ (hX.2 n)

/-- The structure maps of `Σ^∞ A` are monomorphisms (identities). -/
lemma mono_seqSuspension_σ (A : PtSSet.{0}) (m : ℕ) : Mono ((seqSuspension A).σ m) := by
  change Mono (𝟙 _); infer_instance

/-- The structure maps of every truncation are monomorphisms. -/
theorem mono_trunc_σ : ∀ (n : ℕ) (X : Spectrum.{0}), (∀ m, Mono (X.σ m)) → ∀ m, Mono ((trunc n X).σ m)
  | 0, X, _, m => mono_seqSuspension_σ (X.E 0) m
  | n + 1, X, h, 0 => by
      change Mono (X.σ 0 ≫ eqToHom (trunc_E_zero n (shift X)).symm)
      exact mono_comp_eqToHom _ (h 0) _
  | n + 1, X, h, m + 1 => mono_trunc_σ n (shift X) (fun m => h (m + 1)) m

/-- **Every truncation of a spectrum with monomorphic structure maps is strictly cofibrant.** -/
theorem isStrictCofibration_trunc (n : ℕ) (X : Spectrum.{0}) (h : ∀ m, Mono (X.σ m)) :
    Spectrum.IsStrictCofibration (Spectrum.fromZero (trunc n X)) :=
  isStrictCofibration_fromZero_of_mono _ (mono_trunc_σ n X h)

lemma τ_f_zero (n : ℕ) (X : Spectrum.{0}) : (τ n X).f 0 = eqToHom (trunc_E_zero_succ n X) := (τAux n X).2

/-- The levels of `Σ^∞ X_0 ⟶ X^[1]` are monomorphisms. -/
lemma mono_τ_zero_f (X : Spectrum.{0}) (h : Mono (X.σ 0)) : ∀ k, Mono ((τ 0 X).f k)
  | 0 => by rw [τ_f_zero]; infer_instance
  | k + 1 => by
      have := mono_τ_zero_f X h k
      have hσ : Mono ((trunc 1 X).σ k) := by
        cases k with
        | zero =>
          change Mono (X.σ 0 ≫ eqToHom (trunc_E_zero 0 (shift X)).symm)
          exact mono_comp_eqToHom _ h _
        | succ k => change Mono (𝟙 _); infer_instance
      change Mono (PtSSet.smashMap (𝟙 ptCircle) ((τ 0 X).f k) ≫ (trunc 1 X).σ k)
      infer_instance

/-- **The transitions `X^[n] ⟶ X^[n+1]` are level monomorphisms.** -/
theorem mono_τ_f : ∀ (n : ℕ) (X : Spectrum.{0}), (∀ m, Mono (X.σ m)) → ∀ k, Mono ((τ n X).f k)
  | 0, X, h, k => mono_τ_zero_f X (h 0) k
  | n + 1, X, _, 0 => by rw [τ_f_zero]; infer_instance
  | n + 1, X, h, k + 1 => mono_τ_f n (shift X) (fun m => h (m + 1)) k

/-- For strictly cofibrant `X`: truncations strictly cofibrant and transitions level monomorphisms. -/
theorem trunc_cofibrant_clause {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (Spectrum.fromZero X)) :
    (∀ n, Spectrum.IsStrictCofibration (Spectrum.fromZero (trunc n X))) ∧
      ∀ n k, Mono ((τ n X).f k) :=
  ⟨fun n => isStrictCofibration_trunc n X (mono_σ_of_isStrictCofibration hX),
    fun n => mono_τ_f n X (mono_σ_of_isStrictCofibration hX)⟩

/-! ### The free comparison `F̃_n X_n ⟶ X^[n]` -/

/-- **The free comparison `F̃_n X_n ⟶ X^[n]`** (adjunct, level by level, of the identity of `X_n`). -/
def freeTrunc : ∀ (n : ℕ) (X : Spectrum.{0}), (seqFreeSpectrum n).obj (X.E n) ⟶ trunc n X
  | 0, _ => 𝟙 _
  | n + 1, X => (desuspHomEquiv _ (trunc (n + 1) X)).symm (freeTrunc n (shift X))

lemma freeTrunc_succ_f_succ (n : ℕ) (X : Spectrum.{0}) (k : ℕ) :
    (freeTrunc (n + 1) X).f (k + 1) = (freeTrunc n (shift X)).f k := rfl

/-- **`F̃_n X_n ⟶ X^[n]` is an isomorphism in every level `k ≥ n`.** -/
theorem isIso_freeTrunc_f : ∀ (n : ℕ) (X : Spectrum.{0}) (k : ℕ), n ≤ k → IsIso ((freeTrunc n X).f k)
  | 0, _, _, _ => by change IsIso (𝟙 _); infer_instance
  | n + 1, X, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, X, k + 1, h => by
      rw [freeTrunc_succ_f_succ]; exact isIso_freeTrunc_f n (shift X) k (Nat.le_of_succ_le_succ h)

end StableAdams.ConnectiveComplexKTheory.SymStab.Trunc
