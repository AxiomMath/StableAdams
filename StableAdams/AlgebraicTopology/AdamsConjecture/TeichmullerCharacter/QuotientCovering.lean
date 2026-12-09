module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.AssociatedBundle
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.ExponentialPullbackHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient covering `E^M G × ℝ → P_θ` for the exponential pullback `E_θ ≃ A_q`

At the fixed Teichmüller character `θ_T : G_disc → T` and `e(t) = exp(2π i t)`:

* `E_θ = E.pullback = {(a, g) : e(a) = θ_T(g)}` (written additively; `Eθ E` its multiplicative
  copy, a discrete group) acts on `E^M G × ℝ` on the left by `(a, g) • (x, t) = (g • x, t + a)`
  (`smul_eq`);
* `uMap E : E^M G × ℝ → P_θ`, `(x, t) ↦ [x, e(t)]`, is a Mathlib `IsQuotientCoveringMap` for
  `Eθ E` (`isQuotientCoveringMap_uMap`), and also for `A_q` (`AqGroup q`) acting through the
  arithmetic isomorphism `E_θ ≃ A_q` (`isQuotientCoveringMap_uMap_Aq`);
* `E^M G × ℝ` is contractible and `P_θ` is path connected.
-/

open Topology StableAdams.SectionedFibrationClassification MulOpposite
open StableAdams.ArithmeticFractureSquare.CircleJoin

set_option linter.unusedSectionVars false

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichBar

/-! ### Transport of quotient coverings along group isomorphisms -/

theorem isQuotientCoveringMap_compHom {X Y G G' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [Group G'] [MulAction G X] {f : X → Y} (hf : IsQuotientCoveringMap f G)
    (e : G' ≃* G) :
    letI := MulAction.compHom X e.toMonoidHom
    IsQuotientCoveringMap f G' := by
  let _ := MulAction.compHom X e.toMonoidHom
  have hs : ∀ (g' : G') (x : X), g' • x = e g' • x := fun _ _ => rfl
  have := hf.toContinuousConstSMul
  refine
    { toIsQuotientMap := hf.toIsQuotientMap
      continuous_const_smul := fun g' => by
        simp only [hs]; exact continuous_const_smul _
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => ?_
      disjoint := fun x => ?_ }
  · rw [hf.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨e.symm g, by show e.symm g • e₂ = g • e₂; rw [hs, MulEquiv.apply_symm_apply]⟩
    · rintro ⟨g', rfl⟩
      exact ⟨e g', (hs g' e₂).symm⟩
  · obtain ⟨U, hU, hU'⟩ := hf.disjoint x
    refine ⟨U, hU, fun g' hg' => ?_⟩
    have : e g' = 1 := hU' (e g') (by simpa only [hs] using hg')
    simpa using this

variable {q : ℕ} [Fact q.Prime] (E : StableAdams.ArithmeticFractureSquare.ComplexEmbedding q)

/-! ### The group `E_θ` and its action -/

/-- `E_θ` as a multiplicative (discrete) group. -/
abbrev Eθ := Multiplicative E.pullback

/-- The real coordinate `a` of `(a, g) ∈ E_θ`. -/
def eA (m : Eθ E) : ℝ := (m.toAdd : ℝ × Additive (Gdisc q)).1

/-- The group coordinate `g` of `(a, g) ∈ E_θ`. -/
def eG (m : Eθ E) : Gdisc q := (m.toAdd : ℝ × Additive (Gdisc q)).2.toMul

theorem exp_eA (m : Eθ E) : expCircle (eA E m) = E.thetaT (eG E m) := m.toAdd.2

@[simp] theorem eA_one : eA E 1 = 0 := rfl
@[simp] theorem eG_one : eG E 1 = 1 := rfl
@[simp] theorem eA_mul (m n : Eθ E) : eA E (m * n) = eA E m + eA E n := rfl
@[simp] theorem eG_mul (m n : Eθ E) : eG E (m * n) = eG E m * eG E n := rfl
@[simp] theorem eA_inv (m : Eθ E) : eA E m⁻¹ = -eA E m := rfl
@[simp] theorem eG_inv (m : Eθ E) : eG E m⁻¹ = (eG E m)⁻¹ := rfl

theorem Eθ_ext {m n : Eθ E} (ha : eA E m = eA E n) (hg : eG E m = eG E n) : m = n :=
  Multiplicative.toAdd.injective (Subtype.ext (Prod.ext ha (Additive.toMul.injective hg)))

/-- `(a, g) • (x, t) = (g • x, t + a)`. -/
instance actCover : MulAction (Eθ E) (EM (Gdisc q) × ℝ) where
  smul m p := (eG E m • p.1, p.2 + eA E m)
  one_smul p := by
    show ((1 : Gdisc q) • p.1, p.2 + 0) = p
    rw [one_smul, add_zero]
  mul_smul m n p := by
    show ((eG E m * eG E n) • p.1, p.2 + (eA E m + eA E n)) =
      (eG E m • (eG E n • p.1), p.2 + eA E n + eA E m)
    rw [mul_smul, add_comm (eA E m), add_assoc]

theorem smul_eq (m : Eθ E) (p : EM (Gdisc q) × ℝ) : m • p = (eG E m • p.1, p.2 + eA E m) := rfl

instance : ContinuousConstSMul (Eθ E) (EM (Gdisc q) × ℝ) :=
  ⟨fun m => ((continuous_const_smul (eG E m)).comp continuous_fst).prodMk
    (continuous_snd.add continuous_const)⟩

/-! ### The covering map -/

/-- **`u (x, t) = [x, e(t)]`**. -/
def uMap (p : EM (Gdisc q) × ℝ) : Ptheta E.thetaT := pmk E.thetaT p.1 (expCircle p.2)

theorem continuous_uMap : Continuous (uMap E) :=
  (continuous_pmk E.thetaT).comp (continuous_fst.prodMk (continuous_expCircle.comp continuous_snd))

theorem isOpenQuotientMap_expCircle : IsOpenQuotientMap expCircle :=
  ⟨expCircle_surjective, continuous_expCircle, isCoveringMap_expCircle.isOpenMap⟩

theorem uMap_smul (m : Eθ E) (p : EM (Gdisc q) × ℝ) : uMap E (m • p) = uMap E p := by
  rw [uMap, uMap, smul_eq, expCircle_add, exp_eA, mul_comm]
  exact pmk_smul _ _ _ _

/-- **`u : E^M G × ℝ → P_θ` is a quotient covering map for the discrete group `E_θ`.** -/
theorem isQuotientCoveringMap_uMap : IsQuotientCoveringMap (uMap E) (Eθ E) where
  toIsQuotientMap := (isQuotientMap_pmk E.thetaT).comp
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_expCircle).isQuotientMap
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩
    constructor
    · intro h
      obtain ⟨g, hg⟩ := (pmk_eq_iff E.thetaT).1 h
      simp only [Prod.mk.injEq] at hg
      have hmem : ((t₁ - t₂, Additive.ofMul g) : ℝ × Additive (Gdisc q)) ∈ E.pullback := by
        show expCircle (t₁ - t₂) = E.thetaT g
        have h2 : expCircle t₁ = expCircle (t₁ - t₂) * expCircle t₂ := by
          rw [← expCircle_add, sub_add_cancel]
        rw [← hg.2, mul_comm] at h2
        exact (mul_left_cancel (h2.trans (mul_comm _ _))).symm
      refine ⟨Multiplicative.ofAdd ⟨_, hmem⟩, ?_⟩
      show (g • x₂, t₂ + (t₁ - t₂)) = (x₁, t₁)
      rw [hg.1, add_sub_cancel]
    · rintro ⟨m, hm⟩
      change m • (x₂, t₂) = (x₁, t₁) at hm
      rw [← hm]
      exact uMap_smul E m _
  disjoint := by
    rintro ⟨x, t⟩
    obtain ⟨W, hW, hW'⟩ := (isQuotientCoveringMap_πM (D := Gdisc q)).disjoint x
    refine ⟨W ×ˢ Metric.ball t (1 / 2), prod_mem_nhds hW (Metric.ball_mem_nhds _ (by norm_num)),
      fun m hm => ?_⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hp'⟩ := hm
    have hg : eG E m = 1 := hW' _ ⟨_, ⟨p.1, hp.1, rfl⟩, hp'.1⟩
    obtain ⟨n, hn⟩ := (expCircle_eq_one_iff (eA E m)).1 (by rw [exp_eA, hg, map_one])
    have h1 : dist p.2 t < 1 / 2 := hp.2
    have h2 : dist (p.2 + eA E m) t < 1 / 2 := hp'.2
    rw [Real.dist_eq] at h1 h2
    have hlt : |(n : ℝ)| < 1 := by
      rw [← hn]
      calc |eA E m| = |(p.2 + eA E m - t) - (p.2 - t)| := by ring_nf
        _ ≤ |p.2 + eA E m - t| + |p.2 - t| := abs_sub _ _
        _ < 1 := by linarith
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hlt
      have := abs_lt.1 this
      omega
    refine Eθ_ext E ?_ (by rw [hg]; rfl)
    rw [hn, hn0]; simp

/-! ### The `A_q`-action through `E_θ ≃ A_q` -/

/-- The arithmetic isomorphism `E_θ ≃ A_q` (multiplicatively). -/
def eθEquivAq : Eθ E ≃* StableAdams.ArithmeticFractureSquare.AqGroup q :=
  AddEquiv.toMultiplicative E.pullbackEquivAq

/-- `A_q` acting on `E^M G × ℝ` through `E_θ ≃ A_q`. -/
@[instance_reducible] def actCoverAq : MulAction (StableAdams.ArithmeticFractureSquare.AqGroup q) (EM (Gdisc q) × ℝ) :=
  MulAction.compHom _ (eθEquivAq E).symm.toMonoidHom

/-- **`u` is a quotient covering map for `A_q`** acting through `E_θ ≃ A_q`. -/
theorem isQuotientCoveringMap_uMap_Aq :
    letI := actCoverAq E
    IsQuotientCoveringMap (uMap E) (StableAdams.ArithmeticFractureSquare.AqGroup q) :=
  isQuotientCoveringMap_compHom (isQuotientCoveringMap_uMap E) (eθEquivAq E).symm

/-! ### Contractibility and connectedness -/

instance : ContractibleSpace (EM (Gdisc q) × ℝ) := inferInstance

instance pathConnectedSpace_Ptheta : PathConnectedSpace (Ptheta E.thetaT) :=
  (isQuotientCoveringMap_uMap E).surjective.pathConnectedSpace (continuous_uMap E)

/-- A weak homotopy equivalence out of a path-connected space has path-connected target. -/
theorem pathConnectedSpace_of_isWeak {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {f : C(X, Y)} (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f) :
    PathConnectedSpace Y := by
  obtain ⟨hn, hs⟩ := pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace X)
  let e := Equiv.ofBijective _ hf.1
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨e.nonempty_congr.1 hn, e.symm.subsingleton⟩

/-- **The actual homotopy fiber `F_f` of `f = B^M θ_T` is path connected.** -/
theorem pathConnectedSpace_pathFiber :
    PathConnectedSpace (StableAdams.ArithmeticFractureSquare.PathModels.pathFiber (fθ E.thetaT) (π e₀)) :=
  pathConnectedSpace_of_isWeak (isWeak_pthetaFiberMap E.thetaT)

end StableAdams.ArithmeticFractureSquare.TeichBar
