module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.LocallyContractibleBase
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Restricting base trivializations

* `restrictFull`: the restriction of a fibrewise homeomorphism `W × ℂ ≃ₜ W × ℂ` to a smaller base
  `B`;
* `restrictComp`: for a homeomorphism `Θ` from `B × ℂ` to the part of `V × ℂ` over `B` carrying
  `B × {bᵢ}` onto the multisection `D`, the induced homeomorphism from the complement of `D` over
  `B` to `B × (ℂ ∖ {bᵢ})`.
-/

noncomputable section

open unitInterval Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe uX

variable {V : Type*} [TopologicalSpace V] (D : Set (V × ℂ))

section restrict

variable {U : Set V} {W : Set U} (Φ : W × ℂ ≃ₜ {p : U × ℂ // p.1 ∈ W}) (hΦ : ∀ x, (Φ x).1.1 = x.1.1)
  (B : Set V) (hBU : ∀ v ∈ B, v ∈ U) (hBW : ∀ v (h : v ∈ B), (⟨v, hBU v h⟩ : U) ∈ W)

/-- `Φ` applied to a point of `B × ℂ`. -/
def rfK (bz : B × ℂ) : {p : U × ℂ // p.1 ∈ W} := Φ (⟨⟨bz.1.1, hBU _ bz.1.2⟩, hBW _ bz.1.2⟩, bz.2)

include hΦ in
lemma rfK_fst (bz : B × ℂ) : (rfK Φ B hBU hBW bz).1.1.1 = bz.1.1 := congrArg Subtype.val (hΦ _)

include hΦ in
lemma symm_fstF (z : {p : U × ℂ // p.1 ∈ W}) : (Φ.symm z).1.1 = z.1.1 := by
  have := hΦ (Φ.symm z); rw [Homeomorph.apply_symm_apply] at this; exact this.symm

/-- **The full trivialization over a smaller base.** -/
def restrictFull : B × ℂ ≃ₜ {p : V × ℂ // p.1 ∈ B} where
  toFun bz := ⟨((rfK Φ B hBU hBW bz).1.1.1, (rfK Φ B hBU hBW bz).1.2), by
    show (rfK Φ B hBU hBW bz).1.1.1 ∈ B; rw [rfK_fst Φ hΦ]; exact bz.1.2⟩
  invFun p := (⟨p.1.1, p.2⟩, (Φ.symm ⟨(⟨p.1.1, hBU _ p.2⟩, p.1.2), hBW _ p.2⟩).2)
  left_inv bz := by
    have harg : ((⟨⟨(rfK Φ B hBU hBW bz).1.1.1, hBU _ (by rw [rfK_fst Φ hΦ]; exact bz.1.2)⟩,
        hBW _ (by rw [rfK_fst Φ hΦ]; exact bz.1.2)⟩ : W), (Φ.symm (rfK Φ B hBU hBW bz)).2) =
        Φ.symm (rfK Φ B hBU hBW bz) := by
      refine Prod.ext_iff.2 ⟨Subtype.ext ?_, rfl⟩
      exact (symm_fstF Φ hΦ _).symm
    refine Prod.ext_iff.2 ⟨Subtype.ext (rfK_fst Φ hΦ B hBU hBW bz), ?_⟩
    show (Φ.symm ⟨(⟨(rfK Φ B hBU hBW bz).1.1.1, _⟩, (rfK Φ B hBU hBW bz).1.2), _⟩).2 = bz.2
    have : (⟨(⟨(rfK Φ B hBU hBW bz).1.1.1, hBU _ (by rw [rfK_fst Φ hΦ]; exact bz.1.2)⟩,
        (rfK Φ B hBU hBW bz).1.2), hBW _ (by rw [rfK_fst Φ hΦ]; exact bz.1.2)⟩ : {p : U × ℂ // p.1 ∈ W}) =
        rfK Φ B hBU hBW bz := rfl
    rw [this, rfK, Homeomorph.symm_apply_apply]
  right_inv p := by
    apply Subtype.ext
    have hq : rfK Φ B hBU hBW (⟨p.1.1, p.2⟩, (Φ.symm ⟨(⟨p.1.1, hBU _ p.2⟩, p.1.2), hBW _ p.2⟩).2) =
        ⟨(⟨p.1.1, hBU _ p.2⟩, p.1.2), hBW _ p.2⟩ := by
      have harg : ((⟨⟨p.1.1, hBU _ p.2⟩, hBW _ p.2⟩ : W),
          (Φ.symm ⟨(⟨p.1.1, hBU _ p.2⟩, p.1.2), hBW _ p.2⟩).2) =
          Φ.symm ⟨(⟨p.1.1, hBU _ p.2⟩, p.1.2), hBW _ p.2⟩ :=
        Prod.ext_iff.2 ⟨Subtype.ext (symm_fstF Φ hΦ ⟨(⟨p.1.1, hBU _ p.2⟩, p.1.2), hBW _ p.2⟩).symm, rfl⟩
      rw [rfK, harg, Homeomorph.apply_symm_apply]
    show ((rfK Φ B hBU hBW _).1.1.1, (rfK Φ B hBU hBW _).1.2) = p.1
    rw [hq]
  continuous_toFun := by
    have hk : Continuous (rfK Φ B hBU hBW) := Φ.continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).subtype_mk _).subtype_mk _).prodMk continuous_snd)
    exact ((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp hk))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp hk))).subtype_mk _
  continuous_invFun := by
    refine ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk ?_
    refine continuous_snd.comp (Φ.symm.continuous.comp ?_)
    exact ((((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

include hΦ in
lemma restrictFull_fst (bz : B × ℂ) : (restrictFull Φ hΦ B hBU hBW bz).1.1 = bz.1.1 := rfK_fst Φ hΦ B hBU hBW bz

end restrict

section comp

variable {B : Set V} {n : ℕ} (b : Fin n → ℂ) (Θ : B × ℂ ≃ₜ {p : V × ℂ // p.1 ∈ B})
  (hΘ : ∀ x, (Θ x).1.1 = x.1.1) (hΘD : ∀ x, (Θ x).1 ∈ D ↔ ∃ i, x.2 = b i)

include hΘD in
lemma symm_snd_ne (p : {p : V × ℂ // p.1 ∈ B}) (hp : p.1 ∉ D) (i : Fin n) : (Θ.symm p).2 ≠ b i := by
  intro h
  apply hp
  have := (hΘD (Θ.symm p)).2 ⟨i, h⟩
  rwa [Homeomorph.apply_symm_apply] at this

/-- **The complement trivialization induced by a full one.** -/
def restrictComp : compOn D B ≃ₜ B × {z : ℂ // ∀ i, z ≠ b i} where
  toFun s := ((Θ.symm ⟨s.1, s.2.1⟩).1, ⟨(Θ.symm ⟨s.1, s.2.1⟩).2, symm_snd_ne D b Θ hΘD _ s.2.2⟩)
  invFun x := ⟨(Θ (x.1, x.2.1)).1, (Θ (x.1, x.2.1)).2, fun h =>
    (fun ⟨i, hi⟩ => x.2.2 i hi) ((hΘD (x.1, x.2.1)).1 h)⟩
  left_inv s := by
    apply Subtype.ext
    show (Θ ((Θ.symm ⟨s.1, s.2.1⟩).1, (Θ.symm ⟨s.1, s.2.1⟩).2)).1 = s.1
    rw [Prod.mk.eta, Homeomorph.apply_symm_apply]
  right_inv x := by
    have h : Θ.symm ⟨(Θ (x.1, x.2.1)).1, (Θ (x.1, x.2.1)).2⟩ = (x.1, x.2.1) := by
      rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    dsimp only
    refine Prod.ext ?_ (Subtype.ext ?_)
    · have e1 := congrArg Prod.fst h
      exact e1
    · have e2 := congrArg Prod.snd h
      exact e2
  continuous_toFun := by
    have hc : Continuous fun s : compOn D B => Θ.symm ⟨s.1, s.2.1⟩ :=
      Θ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (continuous_fst.comp hc).prodMk ((continuous_snd.comp hc).subtype_mk _)
  continuous_invFun := by
    have hc : Continuous fun x : B × {z : ℂ // ∀ i, z ≠ b i} => Θ (x.1, x.2.1) :=
      Θ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact (continuous_subtype_val.comp hc).subtype_mk _

lemma restrictComp_symm_val (x : B × {z : ℂ // ∀ i, z ≠ b i}) :
    ((restrictComp D b Θ hΘD).symm x).1 = (Θ (x.1, x.2.1)).1 := rfl

end comp

variable {X : Type uX} [TopologicalSpace X] (π : X → V × ℂ)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
