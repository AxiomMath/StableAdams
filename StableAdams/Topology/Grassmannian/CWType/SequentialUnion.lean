module

public import StableAdams.Topology.Grassmannian.Infinite
public import StableAdams.Topology.CWComplex.Attachment.SequentialColimit
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Topology Set Function
open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ConnectiveComplexKTheory.KGeom

universe u

namespace StableAdams.SequentialMappingCone.GrassmannianTail

section General

variable {X : ℕ → Type u} {Z : Type u} [∀ k, TopologicalSpace (X k)]
  (f : ∀ k, C(X k, X (k + 1))) (pad : ∀ k, X k → Z)
  (hp : ∀ k x, pad (k + 1) (f k x) = pad k x)
  (hi : ∀ k, Injective (pad k))

include hp in
theorem pad_emb {m k : ℕ} (hmk : m ≤ k) (x : X m) :
    pad k (emb f hmk x) = pad m x := by
  induction k, hmk using Nat.le_induction with
  | base => rw [emb_self]
  | succ k hmk ih => rw [emb_succ f hmk, hp, ih]

def colimToUnion : C(Colim f, Union.Un pad) :=
  colimDesc f (fun k ↦ ⟨Union.stg pad k, Union.continuous_stg pad k⟩)
    (fun k x ↦ Subtype.ext (hp k x))

@[simp] theorem colimToUnion_stage (k : ℕ) (x : X k) :
    colimToUnion f pad hp (stage f k x) = Union.stg pad k x := rfl

include hi in
theorem colimToUnion_injective : Injective (colimToUnion f pad hp) := by
  intro a b hab
  obtain ⟨m, x, rfl⟩ := stage_surjective f a
  obtain ⟨n, y, rfl⟩ := stage_surjective f b
  apply Quotient.sound
  refine ⟨max m n, le_max_left _ _, le_max_right _ _, hi (max m n) ?_⟩
  rw [pad_emb f pad hp, pad_emb f pad hp]
  exact congrArg Subtype.val hab

theorem colimToUnion_surjective : Surjective (colimToUnion f pad hp) := by
  intro z
  obtain ⟨k, x, rfl⟩ := Union.exists_stg pad z
  exact ⟨stage f k x, rfl⟩

def colimUnionEquiv : Colim f ≃ Union.Un pad :=
  Equiv.ofBijective (colimToUnion f pad hp)
    ⟨colimToUnion_injective f pad hp hi, colimToUnion_surjective f pad hp⟩

@[simp] theorem colimUnionEquiv_symm_stage (k : ℕ) (x : X k) :
    (colimUnionEquiv f pad hp hi).symm (Union.stg pad k x) = stage f k x := by
  apply (colimUnionEquiv f pad hp hi).injective
  exact (colimUnionEquiv f pad hp hi).apply_symm_apply _

def colimUnionHomeomorph : Colim f ≃ₜ Union.Un pad where
  toEquiv := colimUnionEquiv f pad hp hi
  continuous_toFun := (colimToUnion f pad hp).continuous
  continuous_invFun := Union.continuous_of_stg pad fun k ↦ by
    change Continuous ((colimUnionEquiv f pad hp hi).symm ∘ Union.stg pad k)
    have he : (colimUnionEquiv f pad hp hi).symm ∘ Union.stg pad k = stage f k :=
      funext (colimUnionEquiv_symm_stage f pad hp hi k)
    rw [he]
    exact (stage f k).continuous

@[simp] theorem colimUnionHomeomorph_stage (k : ℕ) (x : X k) :
    colimUnionHomeomorph f pad hp hi (stage f k x) = Union.stg pad k x := rfl

def tailStep (r k : ℕ) : C(X (r + k), X (r + (k + 1))) := f (r + k)

def tailPad (r k : ℕ) : X (r + k) → Z := pad (r + k)

include hp in
theorem tailPad_step (r k : ℕ) (x : X (r + k)) :
    tailPad pad r (k + 1) (tailStep f r k x) = tailPad pad r k x := hp (r + k) x

def tailToUnion (r : ℕ) : C(Union.Un (tailPad pad r), Union.Un pad) where
  toFun z := ⟨z.1, by obtain ⟨k, x, hx⟩ := z.2; exact ⟨r + k, x, hx⟩⟩
  continuous_toFun := Union.continuous_of_stg _ fun k ↦ Union.continuous_stg pad (r + k)

theorem tailToUnion_injective (r : ℕ) : Injective (tailToUnion pad r) := by
  intro a b h
  exact Subtype.ext (congrArg (fun z : Union.Un pad ↦ z.1) h)

include f hp in
theorem tailToUnion_surjective (r : ℕ) : Surjective (tailToUnion pad r) := by
  intro z
  obtain ⟨k, x, rfl⟩ := Union.exists_stg pad z
  refine ⟨Union.stg (tailPad pad r) k (emb f (by omega : k ≤ r + k) x), ?_⟩
  exact Subtype.ext (pad_emb f pad hp _ x)

def tailUnionEquiv (r : ℕ) : Union.Un (tailPad pad r) ≃ Union.Un pad :=
  Equiv.ofBijective (tailToUnion pad r)
    ⟨tailToUnion_injective pad r, tailToUnion_surjective f pad hp r⟩

theorem tailUnionEquiv_symm_stage (r k : ℕ) (x : X k) :
    (tailUnionEquiv f pad hp r).symm (Union.stg pad k x) =
      Union.stg (tailPad pad r) k (emb f (by omega : k ≤ r + k) x) := by
  apply (tailUnionEquiv f pad hp r).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (pad_emb f pad hp _ x).symm

def tailUnionHomeomorph (r : ℕ) : Union.Un (tailPad pad r) ≃ₜ Union.Un pad where
  toEquiv := tailUnionEquiv f pad hp r
  continuous_toFun := (tailToUnion pad r).continuous
  continuous_invFun := Union.continuous_of_stg pad fun k ↦ by
    change Continuous ((tailUnionEquiv f pad hp r).symm ∘ Union.stg pad k)
    have he : (tailUnionEquiv f pad hp r).symm ∘ Union.stg pad k =
        Union.stg (tailPad pad r) k ∘ emb f (by omega : k ≤ r + k) :=
      funext (tailUnionEquiv_symm_stage f pad hp r k)
    rw [he]
    exact (Union.continuous_stg _ k).comp (continuous_emb f _)

@[simp] theorem tailUnionHomeomorph_stage (r k : ℕ) (x : X (r + k)) :
    tailUnionHomeomorph f pad hp r (Union.stg (tailPad pad r) k x) =
      Union.stg pad (r + k) x := rfl

def tailColimHomeomorph (r : ℕ) : Colim (tailStep f r) ≃ₜ Union.Un pad :=
  (colimUnionHomeomorph (tailStep f r) (tailPad pad r) (tailPad_step f pad hp r)
    (fun k ↦ hi (r + k))).trans (tailUnionHomeomorph f pad hp r)

@[simp] theorem tailColimHomeomorph_stage (r k : ℕ) (x : X (r + k)) :
    tailColimHomeomorph f pad hp hi r (stage (tailStep f r) k x) =
      Union.stg pad (r + k) x := rfl

end General

def grassStep (n N : ℕ) : C(Grass n N, Grass n (N + 1)) := ⟨aG, continuous_aG⟩

def grassTailHomeomorph (n : ℕ) : Colim (tailStep (grassStep n) n) ≃ₜ Ginf n :=
  tailColimHomeomorph (grassStep n) (padG n) (fun _ P ↦ padG_aG P)
    (padG_injective n) n

@[simp] theorem grassTailHomeomorph_stage (n k : ℕ) (P : Grass n (n + k)) :
    grassTailHomeomorph n (stage (tailStep (grassStep n) n) k P) = stgG n (n + k) P := rfl

theorem grass_pointed_cw_type_of_finite_inputs (n : ℕ) (P₀ : Grass n n)
    (hhep : ∀ k, HasHEP.{0} (tailStep (grassStep n) n k))
    (hcw : ∀ k, HasPointedCWType (Grass n (n + k))
      (emb (tailStep (grassStep n) n) (Nat.zero_le k) P₀)) :
    HasPointedCWType (Ginf n) (stgG n n P₀) := by
  have hc := StableAdams.ArithmeticFractureSquare.CWCat.hasPointedCWType_colim (tailStep (grassStep n) n)
    (fun _ ↦ isClosedEmbedding_aG) hhep P₀ hcw
  exact StableAdams.ArithmeticFractureSquare.CWCat.hasPointedCWType_of_homeomorph hc (grassTailHomeomorph n) rfl

end StableAdams.SequentialMappingCone.GrassmannianTail
