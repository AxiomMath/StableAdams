module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateIntegral

@[expose] public section

/-!
# `B = modAlg S p` as an algebra over `A = ℂ[t, 1/∏(t - s)]`

* `gS S = ∏_{s ∈ S} (X - s)`, `AS S = Localization.Away (gS S)`;
* `coordB`, `polyB : ℂ[X] →ₐ[ℂ] B` (`t ↦ p`), `φB : AS S →ₐ[ℂ] B` (`IsLocalization.liftAlgHom`);
* `φB_mk'`: `φB (a / g^n) = a(t) / g(t)^n` pointwise;
* `trB c t = ∑_{x ∈ p⁻¹ t} c x`; **`exists_trB_eq`**: for `c ∈ B` the trace function comes from `A`.
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- `∏_{s ∈ S} (X - s)`. -/
def gS (S : Finset ℂ) : ℂ[X] := ∏ s ∈ S, (X - C s)

/-- `A = ℂ[t, 1/∏(t - s)]`. -/
abbrev AS (S : Finset ℂ) : Type := Localization.Away (gS S)

lemma eval_gS (S : Finset ℂ) (t : ℂ) : (gS S).eval t = ∏ s ∈ S, (t - s) := by
  simp [gS, eval_prod]

lemma eval_gS_ne_zero {S : Finset ℂ} {t : ℂ} (ht : t ∉ S) : (gS S).eval t ≠ 0 := by
  rw [eval_gS, Finset.prod_ne_zero_iff]
  intro s hs
  exact sub_ne_zero.2 fun h => ht (h ▸ hs)

variable {S : Finset ℂ} {E : Type*} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

variable (S p) in
/-- The coordinate `t` as an element of `B`. -/
def coordB : modAlg S p := ⟨fun e => (p e : ℂ), coord_mem_modAlg⟩

/-- Evaluation of `B` at a point of `E`. -/
def evB (e : E) : modAlg S p →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : E => ℂ) e).comp (modAlg S p).val

@[simp] lemma evB_apply (e : E) (b : modAlg S p) : evB e b = (b : E → ℂ) e := rfl

variable (S p) in
/-- `ℂ[X] → B`, `X ↦ t`. -/
def polyB : ℂ[X] →ₐ[ℂ] modAlg S p := aeval (coordB S p)

lemma polyB_apply (a : ℂ[X]) (e : E) : ((polyB S p a : modAlg S p) : E → ℂ) e = a.eval (p e : ℂ) := by
  have := aeval_algHom_apply (evB (S := S) (p := p) e) (coordB S p) a
  rw [← evB_apply, polyB, ← this]
  rfl

lemma isUnit_polyB_gS : IsUnit (polyB S p (gS S)) := by
  classical
  have hmem : (fun e => ∏ s ∈ S, ((p e : ℂ) - s)⁻¹) ∈ modAlg S p := by
    have : (fun e => ∏ s ∈ S, ((p e : ℂ) - s)⁻¹) = ∏ s ∈ S, fun e => ((p e : ℂ) - s)⁻¹ := by
      funext e; simp [Finset.prod_apply]
    rw [this]
    exact Subalgebra.prod_mem _ fun s hs => inv_sub_mem_modAlg hs
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  funext e
  change ((polyB S p (gS S) : modAlg S p) : E → ℂ) e * ∏ s ∈ S, ((p e : ℂ) - s)⁻¹ = 1
  rw [polyB_apply, eval_gS, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun s hs => mul_inv_cancel₀ ?_
  exact sub_ne_zero.2 fun h => (p e).2 (h ▸ hs)

variable (S p) in
/-- **The algebra map `A → B`.** -/
def φB : AS S →ₐ[ℂ] modAlg S p :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (gS S)) (f := polyB S p) fun y => by
    obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact isUnit_polyB_gS.pow n

lemma φB_mk' (a : ℂ[X]) (n : ℕ) (e : E) :
    ((φB S p (IsLocalization.mk' (AS S) a (⟨gS S ^ n, n, rfl⟩ : Submonoid.powers (gS S))) :
      modAlg S p) : E → ℂ) e = a.eval (p e : ℂ) / (gS S).eval (p e : ℂ) ^ n := by
  have hne : (gS S).eval (p e : ℂ) ^ n ≠ 0 := pow_ne_zero _ (eval_gS_ne_zero (p e).2)
  rw [eq_div_iff hne]
  have h := (IsLocalization.lift_mk'_spec (M := Submonoid.powers (gS S)) (S := AS S)
    (g := (polyB S p).toRingHom) (by
      intro y
      obtain ⟨n, hn⟩ := y.2
      change IsUnit (polyB S p y)
      rw [← hn, map_pow]
      exact isUnit_polyB_gS.pow n) a _ ⟨gS S ^ n, n, rfl⟩).1 rfl
  have h2 := congrArg (fun b : modAlg S p => (b : E → ℂ) e) h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  change ((polyB S p a : modAlg S p) : E → ℂ) e = ((polyB S p (gS S ^ n) * φB S p _ : modAlg S p) : E → ℂ) e at h2
  rw [polyB_apply, Subalgebra.coe_mul, Pi.mul_apply, polyB_apply, eval_pow] at h2
  rw [h2, mul_comm]

variable (hfin : ∀ y, (p ⁻¹' {y}).Finite)

/-- The trace function `t ↦ ∑_{x ∈ p⁻¹ t} c x`, on `E`. -/
def trB (c : E → ℂ) (e : E) : ℂ := ∑ x ∈ (hfin (p e)).toFinset, c x

include hfin in
/-- **Traces of moderate holomorphic functions come from `A`.** -/
theorem exists_trB_eq (hp : IsCoveringMap p) (c : modAlg S p) :
    ∃ α : AS S, ((φB S p α : modAlg S p) : E → ℂ) = trB hfin (c : E → ℂ) := by
  classical
  obtain ⟨d, hd⟩ := card_fibre_const hp hfin
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · refine ⟨0, ?_⟩
    funext e
    have : (hfin (p e)).toFinset = ∅ := Finset.card_eq_zero.1 ((hd _).trans hd0)
    simp [trB, this]
  obtain ⟨M, hM⟩ := exists_charP_coeff_eq_mod hp hfin c.2.1 c.2.2
  obtain ⟨a, ha⟩ := hM (d - 1)
  refine ⟨IsLocalization.mk' (AS S) (-a) (⟨gS S ^ M, M, rfl⟩ : Submonoid.powers (gS S)), ?_⟩
  funext e
  rw [φB_mk']
  have ht := ha (p e : ℂ) (p e).2
  have hmem : (p e : ℂ) ∈ ((↑S : Set ℂ)ᶜ : Set ℂ) := (p e).2
  rw [charP, dite_eq_left hmem] at ht
  have hfib : (hfin ⟨(p e : ℂ), hmem⟩).toFinset = (hfin (p e)).toFinset := rfl
  rw [hfib] at ht
  have hcard : (hfin (p e)).toFinset.card = d := hd _
  have hcoef := prod_X_sub_C_coeff_card_pred (hfin (p e)).toFinset (fun x => (c : E → ℂ) x)
    (by rw [hcard]; exact hdpos)
  rw [hcard] at hcoef
  rw [hcoef] at ht
  rw [eval_neg, neg_div, eval_gS, ← Finset.prod_pow, ← ht, neg_neg]
  rfl

end Artin

end StableAdams.EtaleHomotopyType
