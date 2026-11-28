module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Unramified.Basic
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOverBase
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberInterpolation
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Finite
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberDivision
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B = modAlg S p` is formally unramified over `A = ℂ[t, 1/∏(t - s)]`

* `exists_algHom_ker_eq`: maximal ideals of a finitely generated `ℂ`-algebra are kernels of
  `ℂ`-algebra maps to `ℂ` (Zariski's lemma).
* **`exists_eq_ker_evB`**: every maximal ideal of `B` is the kernel of evaluation at a point of `E`.
* `D_mem_smul`: for every point `x`, `d b ∈ m_x • Ω[B⁄A]` for all `b` (Lagrange, `exists_div_of_vanish`).
* **`formallyUnramified_modAlg`**: by Nakayama, `Ω[B⁄A] = 0`.
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Zariski's lemma over `ℂ`.** -/
lemma exists_algHom_ker_eq {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (m : Ideal R) [m.IsMaximal] : ∃ χ : R →ₐ[ℂ] ℂ, RingHom.ker χ = m := by
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℂ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ m) (Ideal.Quotient.mkₐ_surjective ℂ m)
  haveI := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ m)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := R ⧸ m)
  let e : ℂ ≃ₐ[ℂ] R ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m), ?_⟩
  ext b
  simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [show e.symm (Ideal.Quotient.mk m b) = 0 ↔ Ideal.Quotient.mk m b = 0 by
    constructor
    · intro h; rw [← e.apply_symm_apply (Ideal.Quotient.mk m b), h, map_zero]
    · intro h; rw [h, map_zero]]
  exact Ideal.Quotient.eq_zero_iff_mem

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

/-- `B` as an `A`-algebra. -/
instance algASB : Algebra (AS S) (modAlg S p) := (φB S p).toRingHom.toAlgebra

instance towerASB : IsScalarTower ℂ (AS S) (modAlg S p) :=
  IsScalarTower.of_algebraMap_eq fun c => ((φB S p).commutes c).symm

lemma algebraMap_ASB (a : AS S) : algebraMap (AS S) (modAlg S p) a = φB S p a := rfl

variable (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)

include hp hfin in
lemma finiteType_modAlg : Algebra.FiniteType ℂ (modAlg S p) := by
  haveI : Module.Finite (AS S) (modAlg S p) := finite_modAlg hp hfin
  exact Algebra.FiniteType.trans (S := AS S) inferInstance inferInstance

lemma ker_evB_isMaximal (x : E) : (RingHom.ker (evB (S := S) (p := p) x)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ _ c, by simp⟩

include hp hfin in
/-- **Maximal ideals of `B` are point evaluations.** -/
theorem exists_eq_ker_evB (m : Ideal (modAlg S p)) [hm : m.IsMaximal] :
    ∃ x : E, m = RingHom.ker (evB (S := S) (p := p) x) := by
  classical
  haveI := finiteType_modAlg hp hfin
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq m
  set t₀ := χ (coordB S p)
  have ht₀ : t₀ ∉ S := by
    intro hs
    have hu : coordB S p * ⟨_, inv_sub_mem_modAlg hs⟩ - algebraMap ℂ _ t₀ * ⟨_, inv_sub_mem_modAlg hs⟩ = 1 := by
      apply Subtype.ext
      funext e
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Pi.sub_apply,
        Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Subalgebra.coe_one, Pi.one_apply, coordB]
      rw [← sub_mul, mul_inv_cancel₀]
      exact sub_ne_zero.2 fun h => (p e).2 (h ▸ hs)
    have := congrArg χ hu
    rw [map_sub, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      ← sub_mul, sub_self, zero_mul, map_one] at this
    exact zero_ne_one this
  have hcoord : coordB S p - algebraMap ℂ (modAlg S p) t₀ ∈ m := by
    rw [← hχ, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  set F := (hfin ⟨t₀, ht₀⟩).toFinset
  have hmemF : ∀ y, y ∈ F ↔ (p y : ℂ) = t₀ := fun y => by
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => by rw [h], fun h => Subtype.ext h⟩
  have hF : ∀ y ∈ F, ∀ z ∈ F, p y = p z := fun y hy z hz =>
    Subtype.ext (((hmemF y).1 hy).trans ((hmemF z).1 hz).symm)
  by_contra hne
  push Not at hne
  -- an element of `m` not vanishing at each point of `F`
  have hb : ∀ x ∈ F, ∃ b ∈ m, (b : E → ℂ) x ≠ 0 := by
    intro x _
    by_contra hall
    push Not at hall
    have hle : m ≤ RingHom.ker (evB (S := S) (p := p) x) := fun b hbm => hall b hbm
    exact hne x ((hm.eq_of_le (ker_evB_isMaximal x).ne_top hle))
  choose b hbm hbx using hb
  have hL : ∀ x ∈ F, ∃ L : modAlg S p, (L : E → ℂ) x = 1 ∧ ∀ y ∈ F, y ≠ x → (L : E → ℂ) y = 0 :=
    fun x hx => exists_lagrange hp hfin F hF hx
  choose L hL1 hL0 using hL
  let c : modAlg S p := ∑ x ∈ F.attach, L x.1 x.2 * b x.1 x.2
  have hcm : c ∈ m := Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (hbm x.1 x.2)
  have hval : ∀ (f : F → modAlg S p) (y : E),
      ((∑ x ∈ F.attach, f x : modAlg S p) : E → ℂ) y = ∑ x ∈ F.attach, (f x : E → ℂ) y := by
    intro f y
    rw [show ((∑ x ∈ F.attach, f x : modAlg S p) : E → ℂ) = ∑ x ∈ F.attach, (f x : E → ℂ) from
      map_sum (modAlg S p).val _ _, Finset.sum_apply]
  have hcy : ∀ y (hy : y ∈ F), (c : E → ℂ) y = (b y hy : E → ℂ) y := by
    intro y hy
    rw [hval]
    rw [Finset.sum_eq_single ⟨y, hy⟩]
    · rw [Subalgebra.coe_mul, Pi.mul_apply, hL1, one_mul]
    · intro x _ hxy
      rw [Subalgebra.coe_mul, Pi.mul_apply, hL0 x.1 x.2 y hy (fun h => hxy (Subtype.ext h.symm)),
        zero_mul]
    · intro h; exact absurd (Finset.mem_attach _ _) h
  let h : modAlg S p := ∑ x ∈ F.attach, algebraMap ℂ (modAlg S p) ((c : E → ℂ) x.1)⁻¹ * L x.1 x.2
  have hhe : ∀ e (heF : e ∈ F), (h : E → ℂ) e = ((c : E → ℂ) e)⁻¹ := by
    intro e heF
    rw [hval, Finset.sum_eq_single ⟨e, heF⟩]
    · rw [Subalgebra.coe_mul, Pi.mul_apply, hL1, mul_one, Subalgebra.coe_algebraMap,
        Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    · intro x _ hxe
      rw [Subalgebra.coe_mul, Pi.mul_apply, hL0 x.1 x.2 e heF (fun h => hxe (Subtype.ext h.symm)),
        mul_zero]
    · intro h; exact absurd (Finset.mem_attach _ _) h
  have hw : ∀ e, (p e : ℂ) = t₀ → ((c * h - 1 : modAlg S p) : E → ℂ) e = 0 := by
    intro e he
    have heF : e ∈ F := (hmemF e).2 he
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, Pi.sub_apply,
      Pi.mul_apply, Pi.one_apply]
    rw [hhe e heF, mul_inv_cancel₀ (by rw [hcy e heF]; exact hbx e heF), sub_self]
  obtain ⟨b', hb'⟩ := exists_div_of_vanish hp hfin (c * h - 1) ht₀ hw
  have h1 : (1 : modAlg S p) = c * h - (coordB S p - algebraMap ℂ (modAlg S p) t₀) * b' := by
    rw [← hb']; ring
  have : (1 : modAlg S p) ∈ m := by
    rw [h1]
    exact m.sub_mem (m.mul_mem_right _ hcm) (m.mul_mem_right _ hcoord)
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 this)

lemma coordB_eq_algebraMap :
    coordB S p = algebraMap (AS S) (modAlg S p) (algebraMap ℂ[X] (AS S) X) := by
  rw [algebraMap_ASB, φB, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  simp [polyB]

lemma D_coord_sub (t₀ : ℂ) :
    KaehlerDifferential.D (AS S) (modAlg S p) (coordB S p - algebraMap ℂ (modAlg S p) t₀) = 0 := by
  rw [map_sub, coordB_eq_algebraMap, Derivation.map_algebraMap,
    IsScalarTower.algebraMap_apply ℂ (AS S) (modAlg S p), Derivation.map_algebraMap, sub_zero]

include hp hfin in
/-- **Differentials lie in `m_x • Ω`.** -/
theorem D_mem_smul (x : E) (b : modAlg S p) :
    KaehlerDifferential.D (AS S) (modAlg S p) b ∈
      RingHom.ker (evB (S := S) (p := p) x) • (⊤ : Submodule (modAlg S p) Ω[modAlg S p⁄AS S]) := by
  classical
  set m := RingHom.ker (evB (S := S) (p := p) x)
  set D := KaehlerDifferential.D (AS S) (modAlg S p)
  set t₀ : ℂ := (p x : ℂ)
  set F := (hfin (p x)).toFinset
  have hxF : x ∈ F := by simp [F]
  have hmemF : ∀ y, y ∈ F ↔ (p y : ℂ) = t₀ := fun y => by
    simp only [F, Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => by rw [h], fun h => Subtype.ext h⟩
  have hF : ∀ y ∈ F, ∀ z ∈ F, p y = p z := fun y hy z hz =>
    Subtype.ext (((hmemF y).1 hy).trans ((hmemF z).1 hz).symm)
  obtain ⟨L, hL1, hL0⟩ := exists_lagrange hp hfin F hF hxF
  set c : modAlg S p := b - algebraMap ℂ (modAlg S p) ((b : E → ℂ) x)
  have hc : c ∈ m := by
    simp [m, RingHom.mem_ker, c, Subalgebra.coe_sub]
  have hu : coordB S p - algebraMap ℂ (modAlg S p) t₀ ∈ m := by
    simp [m, RingHom.mem_ker, coordB, t₀]
  have h1L : 1 - L ∈ m := by
    simp [m, RingHom.mem_ker, hL1]
  have hw : ∀ e, (p e : ℂ) = (p x : ℂ) → ((c * L : modAlg S p) : E → ℂ) e = 0 := by
    intro e he
    have heF : e ∈ F := (hmemF e).2 he
    rw [Subalgebra.coe_mul, Pi.mul_apply]
    by_cases hex : e = x
    · subst hex; simp [c]
    · rw [hL0 e heF hex, mul_zero]
  obtain ⟨b', hb'⟩ := exists_div_of_vanish hp hfin (c * L) (p x).2 hw
  have hDc : L • D c = (coordB S p - algebraMap ℂ (modAlg S p) t₀) • D b' - c • D L := by
    have h1 := congrArg D hb'
    rw [Derivation.leibniz, Derivation.leibniz, D_coord_sub, smul_zero, add_zero] at h1
    rw [← h1]
    abel
  have hDb : D b = D c := by
    simp only [c, map_sub, IsScalarTower.algebraMap_apply ℂ (AS S) (modAlg S p),
      Derivation.map_algebraMap, sub_zero]
  have hsplit : D c = L • D c + (1 - L) • D c := by
    have := add_smul L (1 - L) (D c)
    rw [add_sub_cancel, one_smul] at this
    exact this
  rw [hDb, hsplit, hDc]
  refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem_smul hu Submodule.mem_top
  · exact Submodule.smul_mem_smul hc Submodule.mem_top
  · exact Submodule.smul_mem_smul h1L Submodule.mem_top

include hp hfin in
/-- **`B` is formally unramified over `A`.** -/
theorem formallyUnramified_modAlg : Algebra.FormallyUnramified (AS S) (modAlg S p) := by
  haveI : Module.Finite (AS S) (modAlg S p) := finite_modAlg hp hfin
  rw [Algebra.formallyUnramified_iff]
  set Ω := Ω[modAlg S p⁄AS S]
  have hfg : (⊤ : Submodule (modAlg S p) Ω).FG := Module.Finite.fg_top
  set J := Module.annihilator (modAlg S p) Ω
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨x, rfl⟩ := exists_eq_ker_evB hp hfin m
    have hle : (⊤ : Submodule (modAlg S p) Ω) ≤ RingHom.ker (evB (S := S) (p := p) x) • ⊤ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      rw [KaehlerDifferential.span_range_derivation]
      exact D_mem_smul hp hfin x b
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ hfg hle
    have hrJ : r ∈ J := Module.mem_annihilator.2 fun ω => hr ω Submodule.mem_top
    have hrm := hJm hrJ
    have : (1 : modAlg S p) ∈ RingHom.ker (evB (S := S) (p := p) x) := by
      have := Ideal.sub_mem _ hrm hr1
      simpa using this
    exact hm.ne_top ((Ideal.eq_top_iff_one _).2 this)
  refine ⟨fun a b => ?_⟩
  have h1 : (1 : modAlg S p) ∈ J := by rw [hJ]; trivial
  have ha : a = 0 := by rw [← one_smul (modAlg S p) a]; exact Module.mem_annihilator.1 h1 a
  have hb : b = 0 := by rw [← one_smul (modAlg S p) b]; exact Module.mem_annihilator.1 h1 b
  rw [ha, hb]

end Artin

end StableAdams.EtaleHomotopyType
