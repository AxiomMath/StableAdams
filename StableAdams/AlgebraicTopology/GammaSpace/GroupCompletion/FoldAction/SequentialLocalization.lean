module

public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Lemma

@[expose] public section

namespace StableAdams.McDuffSegalGroupCompletion

universe u v v' w w'

/-- The four sequential localization conditions, with independent carrier universes. -/
def SeqData {R : Type u} [CommRing R] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (a : M →ₗ[R] M) (b : N →ₗ[R] N) (f : M →ₗ[R] N) : Prop :=
  f ∘ₗ a = b ∘ₗ f ∧ Function.Bijective b ∧
    (∀ y, ∃ k x, (b ^ k) y = f x) ∧
    ∀ x x', f x = f x' → ∃ k, (a ^ k) x = (a ^ k) x'

section
variable {R : Type u} [CommRing R]
  {M : Type v} {M' : Type v'} {N : Type w} {N' : Type w'}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  {a : M →ₗ[R] M} {a' : M' →ₗ[R] M'} {b : N →ₗ[R] N} {b' : N' →ₗ[R] N'}
  {f : M →ₗ[R] N} {f' : M' →ₗ[R] N'}

lemma map_pow (e : M →ₗ[R] M') (he : ∀ x, e (a x) = a' (e x)) (k : ℕ) (x : M) :
    e ((a ^ k) x) = (a' ^ k) (e x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, he]

theorem SeqData.transport (h : SeqData a b f) (e : M ≃ₗ[R] M') (d : N ≃ₗ[R] N')
    (ha : ∀ x, e (a x) = a' (e x)) (hb : ∀ y, d (b y) = b' (d y))
    (hf : ∀ x, d (f x) = f' (e x)) : SeqData a' b' f' := by
  obtain ⟨hcomm, hbij, him, heq⟩ := h
  refine ⟨LinearMap.ext (fun x' => ?_), ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x'
    change f' (a' (e x)) = b' (f' (e x))
    calc
      f' (a' (e x)) = d (f (a x)) := by rw [← ha, hf]
      _ = d (b (f x)) := congrArg d (LinearMap.congr_fun hcomm x)
      _ = b' (f' (e x)) := by rw [hb, hf]
  · intro y' z' hyz
    obtain ⟨y, rfl⟩ := d.surjective y'
    obtain ⟨z, rfl⟩ := d.surjective z'
    apply congrArg d
    apply hbij.1
    apply d.injective
    exact (hb y).trans (hyz.trans (hb z).symm)
  · intro y'
    obtain ⟨y, rfl⟩ := d.surjective y'
    obtain ⟨z, hz⟩ := hbij.2 y
    exact ⟨d z, (hb z).symm.trans (congrArg d hz)⟩
  · intro y'
    obtain ⟨y, rfl⟩ := d.surjective y'
    obtain ⟨k, x, hx⟩ := him y
    refine ⟨k, e x, ?_⟩
    exact (map_pow d.toLinearMap hb k y).symm.trans ((congrArg d hx).trans (hf x))
  · intro x' y' hxy
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    have h : f x = f y := d.injective ((hf x).trans (hxy.trans (hf y).symm))
    obtain ⟨k, hk⟩ := heq x y h
    exact ⟨k, (map_pow e.toLinearMap ha k x).symm.trans
      ((congrArg e hk).trans (map_pow e.toLinearMap ha k y))⟩

theorem seqData_iff (e : M ≃ₗ[R] M') (d : N ≃ₗ[R] N')
    (ha : ∀ x, e (a x) = a' (e x)) (hb : ∀ y, d (b y) = b' (d y))
    (hf : ∀ x, d (f x) = f' (e x)) : SeqData a b f ↔ SeqData a' b' f' := by
  refine ⟨fun h => h.transport e d ha hb hf, fun h => ?_⟩
  apply h.transport e.symm d.symm
  · intro x'
    obtain ⟨x, rfl⟩ := e.surjective x'
    simpa only [LinearEquiv.symm_apply_apply] using congrArg e.symm (ha x).symm
  · intro y'
    obtain ⟨y, rfl⟩ := d.surjective y'
    simpa only [LinearEquiv.symm_apply_apply] using congrArg d.symm (hb y).symm
  · intro x'
    obtain ⟨x, rfl⟩ := e.surjective x'
    simpa only [LinearEquiv.symm_apply_apply] using congrArg d.symm (hf x).symm

end
end StableAdams.McDuffSegalGroupCompletion
