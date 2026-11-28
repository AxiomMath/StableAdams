module

public import StableAdams.Topology.Category.CGWH.Smash.Iterated.Flattening
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Permutations of iterated smashes reorder coordinates

There is no injectivity
requirement on the permutation action.

* `Flat.permHomeo F σ : Flat F ≃ₜ Flat (F ∘ σ)`: for every bijection `σ : ι' ≃ ι` of the index
  set of a family `F`, the coordinate permutation `p ↦ p ∘ σ` of the `k`-product descends to a
  homeomorphism of the collapses along the fat wedges (`Flat.permHomeo_mk`). Nothing is assumed
  about the family: `F ∘ σ` may equal `F` for `σ ≠ 1` (repeated factors).
  It preserves the base point (`Flat.permHomeo_base`).
* `Flat.congrHomeo h : Flat G ≃ₜ Flat G'` for an equality `h : G = G'` of families.
-/

open Topology

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm

open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash

/-! ### Permuting the coordinates of a collapsed `k`-product -/

section FlatPerm

variable {ι ι' : Type} (F : ι → PSpace.{u}) (σ : ι' ≃ ι)

/-- The coordinate permutation `p ↦ p ∘ σ`. -/
def reorder (p : ∀ i, (F i).X) : ∀ j, ((F ∘ σ) j).X := fun j => p (σ j)

lemma reorder_eq_symm (p : ∀ i, (F i).X) :
    reorder F σ p = (Equiv.piCongrLeft (fun i => (F i).X) σ).symm p := by
  funext j
  simp [reorder, Equiv.piCongrLeft_symm_apply]

lemma piCongrLeft_reorder (p : ∀ i, (F i).X) :
    Equiv.piCongrLeft (fun i => (F i).X) σ (reorder F σ p) = p := by
  rw [reorder_eq_symm, Equiv.apply_symm_apply]

lemma reorder_piCongrLeft (q : ∀ j, (F (σ j)).X) :
    reorder F σ (Equiv.piCongrLeft (fun i => (F i).X) σ q) = q := by
  rw [reorder_eq_symm, Equiv.symm_apply_apply]

lemma eq_pt_congr {i i' : ι} (h : i' = i) (p : ∀ i, (F i).X) :
    p i' = (F i').pt ↔ p i = (F i).pt := by subst h; rfl

lemma fat_reorder_iff (p : ∀ i, (F i).X) : Fat (F ∘ σ) (reorder F σ p) ↔ Fat F p := by
  constructor
  · rintro ⟨j, h⟩; exact ⟨σ j, h⟩
  · rintro ⟨i, h⟩
    exact ⟨σ.symm i, (eq_pt_congr F (σ.apply_symm_apply i) p).2 h⟩

lemma continuous_reorder_k :
    Continuous (fun p : KSpace (∀ i, (F i).X) =>
      (show KSpace (∀ j, ((F ∘ σ) j).X) from reorder F σ (show ∀ i, (F i).X from p))) :=
  continuous_kmap (X := ∀ i, (F i).X) (Y := ∀ j, ((F ∘ σ) j).X) (f := reorder F σ)
    (continuous_pi fun j => continuous_apply (σ j))

lemma continuous_reorderInv_k :
    Continuous (fun q : KSpace (∀ j, ((F ∘ σ) j).X) =>
      (show KSpace (∀ i, (F i).X) from
        Equiv.piCongrLeft (fun i => (F i).X) σ (show ∀ j, ((F ∘ σ) j).X from q))) :=
  continuous_kmap (X := ∀ j, ((F ∘ σ) j).X) (Y := ∀ i, (F i).X)
    (f := Equiv.piCongrLeft (fun i => (F i).X) σ)
    (Homeomorph.piCongrLeft (Y := fun i => (F i).X) σ).continuous

/-- The descended coordinate permutation. -/
def Flat.perm : Flat F → Flat (F ∘ σ) :=
  Quot.lift (fun p : KSpace (∀ i, (F i).X) => Flat.mk (reorder F σ p)) fun p q h =>
    (Flat.mk_eq_iff _ _).2 (Or.inr ⟨(fat_reorder_iff F σ p).2 h.1, (fat_reorder_iff F σ q).2 h.2⟩)

/-- The descended inverse permutation. -/
def Flat.permInv : Flat (F ∘ σ) → Flat F :=
  Quot.lift (fun q : KSpace (∀ j, ((F ∘ σ) j).X) =>
      Flat.mk (Equiv.piCongrLeft (fun i => (F i).X) σ q)) fun p q h => by
    have e : ∀ q : ∀ j, (F (σ j)).X,
        Fat F (Equiv.piCongrLeft (fun i => (F i).X) σ q) ↔ Fat (F ∘ σ) q := fun q => by
      rw [← fat_reorder_iff F σ, reorder_piCongrLeft]
    exact (Flat.mk_eq_iff _ _).2 (Or.inr ⟨(e p).2 h.1, (e q).2 h.2⟩)

/-- **Coordinate permutations descend to homeomorphisms of the collapsed `k`-products**, for an
arbitrary bijection of the indices (no injectivity condition on the family). -/
def Flat.permHomeo : Flat F ≃ₜ Flat (F ∘ σ) where
  toFun := Flat.perm F σ
  invFun := Flat.permInv F σ
  left_inv x := by
    obtain ⟨p, rfl⟩ := Quot.mk_surjective x
    exact congrArg (Flat.mk (F := F)) (piCongrLeft_reorder F σ p)
  right_inv x := by
    obtain ⟨q, rfl⟩ := Quot.mk_surjective x
    exact congrArg (Flat.mk (F := F ∘ σ)) (reorder_piCongrLeft F σ q)
  continuous_toFun := continuous_quot_lift _ (Flat.continuous_mk.comp (continuous_reorder_k F σ))
  continuous_invFun :=
    continuous_quot_lift _ (Flat.continuous_mk.comp (continuous_reorderInv_k F σ))

/-- **The descended permutation reorders coordinates**: `[p] ↦ [p ∘ σ]`. -/
@[simp] theorem Flat.permHomeo_mk (p : KSpace (∀ i, (F i).X)) :
    Flat.permHomeo F σ (Flat.mk p) = Flat.mk (fun j => (show ∀ i, (F i).X from p) (σ j)) := rfl

theorem Flat.permHomeo_base : Flat.permHomeo F σ (Flat.base F) = Flat.base (F ∘ σ) := rfl

end FlatPerm

/-! ### Equal families -/

section Congr

variable {ι : Type*}

/-- Transport of points along an equality of pointed spaces. -/
def castPt {P Q : PSpace.{u}} (h : P = Q) : P.X → Q.X := cast (congrArg PSpace.X h)

@[simp] lemma castPt_rfl {P : PSpace.{u}} (x : P.X) : castPt (rfl : P = P) x = x := rfl

/-- `Flat G ≃ₜ Flat G'` for equal families. -/
def Flat.congrHomeo {G G' : ι → PSpace.{u}} (h : G = G') : Flat G ≃ₜ Flat G' :=
  h ▸ Homeomorph.refl _

lemma Flat.congrHomeo_mk {G G' : ι → PSpace.{u}} (h : G = G') (p : KSpace (∀ i, (G i).X)) :
    Flat.congrHomeo h (Flat.mk p) =
      Flat.mk (fun i => castPt (congrFun h i) ((show ∀ i, (G i).X from p) i)) := by
  subst h; rfl

end Congr

end StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm

end
