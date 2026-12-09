module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.MatchingObjectEtale
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid hypercoverings are étale hypercoverings when `Ω` is separably closed

The hypercovering property of a rigid hypercovering (`RigidHypercover.isHypercoveringAugmentation`)
needs the residue fields of `X` and of every matching object to embed into `Ω`. All terms and all
matching objects of a rigid hypercovering are étale over `X`, and residue-field extensions along
étale maps are finite separable. So when `Ω` is separably closed, the embeddings for the matching
objects follow from those for `X`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω]

/-- Residue-field embeddings into a separably closed field extend along étale maps. -/
lemma residueField_embed_of_etale [IsSepClosed Ω] {T Y : Scheme.{u}} (f : T ⟶ Y) [Etale f]
    (hY : ∀ y : Y, Nonempty (Y.residueField y ⟶ CommRingCat.of Ω)) (t : T) :
    Nonempty (T.residueField t ⟶ CommRingCat.of Ω) := by
  obtain ⟨φ⟩ := hY (f.base t)
  let : Algebra (Y.residueField (f.base t)) (T.residueField t) :=
    (f.residueFieldMap t).hom.toAlgebra
  let : Algebra (Y.residueField (f.base t)) Ω := φ.hom.toAlgebra
  exact ⟨CommRingCat.ofHom (IsSepClosed.lift (K := Y.residueField (f.base t))
    (L := T.residueField t) (M := Ω)).toRingHom⟩

namespace RigidHypercover

variable {X : Scheme.{u}} (R : RigidHypercover Ω X)

/-- All terms of a rigid hypercovering are étale over `X`. -/
lemma etale_obj : ∀ (n k : ℕ), k ≤ n → Etale (R.W.obj (op ⦋k⦌)).hom := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [← R.w₀]
    infer_instance
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · exact ih k (by omega)
    obtain rfl : k = n + 1 := by omega
    have hM : Etale (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom :=
      etale_cosk_obj ((SimplicialObject.truncation n).obj R.W)
        (fun j => ih j.unop.obj.len j.unop.property) _
    have hw := Over.w (((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌))
    have : (R.W.obj (op ⦋n + 1⦌)).hom = (R.e n).hom ≫ (R.A n).totalMap ≫
        (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom := by
      rw [← Category.assoc, R.w n]
      exact hw.symm
    rw [this]
    infer_instance

/-- All matching objects of a rigid hypercovering are étale over `X`. -/
lemma etale_matchingObj (n : ℕ) :
    Etale (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom :=
  etale_cosk_obj ((SimplicialObject.truncation n).obj R.W)
    (fun j => R.etale_obj j.unop.obj.len j.unop.obj.len le_rfl) _

/-- **Rigid hypercoverings are étale hypercoverings** (Stacks 09X8), for `Ω` separably closed and
receiving the residue fields of `X`. -/
theorem isHypercoveringAugmentation_of_isSepClosed [IsSepClosed Ω]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) :
    IsHypercoveringAugmentation Scheme.etalePretopology (R.W ⋙ Over.forget X)
      (overAugmentation R.W) :=
  R.isHypercoveringAugmentation hΩ₀ fun n z =>
    have := R.etale_matchingObj n
    residueField_embed_of_etale (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom hΩ₀ z

end RigidHypercover

end StableAdams.EtaleHomotopyType
