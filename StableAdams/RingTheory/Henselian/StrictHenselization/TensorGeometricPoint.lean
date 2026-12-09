/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Henselian.StrictHenselization.BaseChange
public import StableAdams.RingTheory.Henselian.GeometricPoint
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Geometric points of a finite algebra over the strict henselization

Let `A → Ω` be a geometric point, `Sh A Ω` the strict henselization with point `Φ`, and `B` an
`A`-algebra.

* `isStrictlyHenselian`: for `Ω` separably closed, `Sh A Ω` is strictly henselian;
* `extPt ψ : Sh A Ω ⊗[A] B → Ω`, the extension of an `A`-algebra map `ψ : B → Ω` by `Φ`;
* **`tensorPtEquiv`**: `A`-algebra maps `B → Ω` are the same as geometric points of `Sh A Ω ⊗[A] B`
  over the closed geometric point of `Sh A Ω` (`GeomPt`);
* **`geomPtMax`** (`Ω` algebraically closed, `B` finite): these correspond to the maximal ideals
  of `Sh A Ω ⊗[A] B`, `ψ ↦ ker (extPt ψ)`;
* **`extPt_splitIdem`**: the splitting idempotent `e_M` is `1` at the point `ψ` if
  `M = ker (extPt ψ)`, and `0` otherwise. So the descended idempotents
  (`exists_stage_splitIdem`) separate the geometric points of `Spec B` over `A → Ω`: each point
  lies on exactly one factor.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]

/-- **The strict henselization is strictly henselian.** -/
instance isStrictlyHenselian [IsSepClosed Ω] : IsStrictlyHenselian (Sh A Ω) where
  isSepClosed := isSepClosed_residueField

/-- The point `Φ`, as an `A`-algebra map. -/
def Φₐ : Sh A Ω →ₐ[A] Ω := { Φ with commutes' := Φ_algebraMap }

lemma Φₐ_apply (x : Sh A Ω) : Φₐ x = Φ x := rfl

/-- The point on the residue field. -/
abbrev Φres : ResidueField (Sh A Ω) →+* Ω := ResidueField.lift (Φ (A := A) (Ω := Ω))

variable (B : Type u) [CommRing B] [Algebra A B]

/-- The extension of a point `ψ : B → Ω` to `Sh A Ω ⊗[A] B`. -/
def extPt (ψ : B →ₐ[A] Ω) : (Sh A Ω) ⊗[A] B →ₐ[A] Ω :=
  Algebra.TensorProduct.lift Φₐ ψ fun _ _ => Commute.all _ _

lemma extPt_tmul (ψ : B →ₐ[A] Ω) (s : Sh A Ω) (b : B) : extPt B ψ (s ⊗ₜ b) = Φ s * ψ b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The restriction of a geometric point of `Sh A Ω ⊗[A] B` to `B`. -/
def ptInv [IsSepClosed Ω]
    (ψ' : Constructible.GeomPt (R := Sh A Ω) ((Sh A Ω) ⊗[A] B) (Φres (A := A) (Ω := Ω))) :
    B →ₐ[A] Ω :=
  { ψ'.1.comp (Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω) (B := B)).toRingHom with
    commutes' := fun a => by
      have h := congrArg (fun g => g (algebraMap A (Sh A Ω) a)) ψ'.2
      simp only [RingHom.comp_apply, ResidueField.lift_residue_apply, Φ_algebraMap] at h
      change ψ'.1 ((1 : Sh A Ω) ⊗ₜ algebraMap A B a) = algebraMap A Ω a
      rw [← h]
      change ψ'.1 ((1 : Sh A Ω) ⊗ₜ algebraMap A B a) = ψ'.1 (algebraMap A (Sh A Ω) a ⊗ₜ (1 : B))
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (TensorProduct.smul_tmul _ _ _).symm }

lemma ptInv_apply [IsSepClosed Ω]
    (ψ' : Constructible.GeomPt (R := Sh A Ω) ((Sh A Ω) ⊗[A] B) (Φres (A := A) (Ω := Ω))) (b : B) :
    ptInv B ψ' b = ψ'.1 ((1 : Sh A Ω) ⊗ₜ b) := rfl

/-- **Points of `B` are geometric points of `Sh A Ω ⊗[A] B` over the closed point.** -/
def tensorPtEquiv [IsSepClosed Ω] : (B →ₐ[A] Ω) ≃
    Constructible.GeomPt (R := Sh A Ω) ((Sh A Ω) ⊗[A] B) (Φres (A := A) (Ω := Ω)) where
  toFun ψ := ⟨(extPt B ψ).toRingHom, by
    ext s
    change extPt B ψ (s ⊗ₜ 1) = Φres (residue _ s)
    rw [extPt_tmul, map_one, mul_one, ResidueField.lift_residue_apply]⟩
  invFun := ptInv B
  left_inv ψ := by
    ext b
    change extPt B ψ ((1 : Sh A Ω) ⊗ₜ b) = ψ b
    rw [extPt_tmul, map_one, one_mul]
  right_inv ψ' := by
    apply Subtype.ext
    apply RingHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s b =>
      have h := congrArg (fun g => g s) ψ'.2
      simp only [RingHom.comp_apply, ResidueField.lift_residue_apply] at h
      have h' : ψ'.1 (s ⊗ₜ (1 : B)) = Φ s := h
      have e : s ⊗ₜ[A] b = (s ⊗ₜ[A] (1 : B)) * ((1 : Sh A Ω) ⊗ₜ b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change extPt B (ptInv B ψ') (s ⊗ₜ b) = ψ'.1 (s ⊗ₜ b)
      rw [extPt_tmul, ptInv_apply, e, map_mul, h']
    | add x y hx hy => simp only [map_add, hx, hy]

lemma tensorPtEquiv_apply [IsSepClosed Ω] (ψ : B →ₐ[A] Ω) :
    (tensorPtEquiv B ψ).1 = (extPt B ψ).toRingHom := rfl

variable [Module.Finite A B]

/-- **Geometric points of `Spec B` over `A → Ω` ↔ maximal ideals of `Sh A Ω ⊗[A] B`**
(`Ω` algebraically closed). -/
def geomPtMax [IsAlgClosed Ω] : (B →ₐ[A] Ω) ≃ MaximalSpectrum ((Sh A Ω) ⊗[A] B) :=
  (tensorPtEquiv B).trans Constructible.geomPtEquiv

lemma geomPtMax_asIdeal [IsAlgClosed Ω] (ψ : B →ₐ[A] Ω) :
    (geomPtMax B ψ).asIdeal = RingHom.ker (extPt B ψ) := rfl

/-- An idempotent in a field is `0` or `1`. -/
lemma idem_field_eq {K : Type*} [Field K] {x : K} (h : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  have : x * (x - 1) = 0 := by rw [mul_sub, mul_one, h.eq, sub_self]
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

open Classical in
/-- **The splitting idempotents separate the geometric points**: `e_M` is `1` at `ψ` when
`M = ker (extPt ψ)` and `0` otherwise. -/
theorem extPt_splitIdem [IsAlgClosed Ω] (ψ : B →ₐ[A] Ω) (M : MaximalSpectrum ((Sh A Ω) ⊗[A] B))
    [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] :
    extPt B ψ (Constructible.splitIdem (Sh A Ω) M) = if geomPtMax B ψ = M then 1 else 0 := by
  split_ifs with h
  · subst h
    have hn : Constructible.splitIdem (Sh A Ω) (geomPtMax B ψ) ∉ (geomPtMax B ψ).asIdeal :=
      Constructible.splitIdem_notMem _
    rw [geomPtMax_asIdeal] at hn
    rcases idem_field_eq ((Constructible.splitIdem_idem (R := Sh A Ω) (geomPtMax B ψ)).map
      (extPt B ψ)) with h0 | h1
    · exact absurd h0 hn
    · exact h1
  · have hm : Constructible.splitIdem (Sh A Ω) M ∈ (geomPtMax B ψ).asIdeal :=
      Constructible.splitIdem_mem (R := Sh A Ω) h
    rw [geomPtMax_asIdeal] at hm
    exact hm

/-- The point `ψ` restricted to a stage: `N.P.Ring ⊗[A] B → Ω`. -/
def stagePt (N : PtNbhd A Ω) (ψ : B →ₐ[A] Ω) : N.P.Ring ⊗[A] B →ₐ[A] Ω :=
  Algebra.TensorProduct.lift N.φ ψ fun _ _ => Commute.all _ _

omit [Module.Finite A B] in
lemma extPt_toShT (N : PtNbhd A Ω) (ψ : B →ₐ[A] Ω) (x : N.P.Ring ⊗[A] B) :
    extPt B ψ (toShT B N x) = stagePt B N ψ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s b =>
    change extPt B ψ (toShₐ N s ⊗ₜ b) = _
    rw [extPt_tmul, stagePt, Algebra.TensorProduct.lift_tmul, toShₐ_apply, Φ_toSh]
  | add x y hx hy => simp only [map_add, hx, hy]

end StrictHenselization

end StableAdams.EtaleHomotopyType
