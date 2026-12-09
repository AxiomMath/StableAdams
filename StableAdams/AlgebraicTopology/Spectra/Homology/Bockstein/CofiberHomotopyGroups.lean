module

public import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.EilenbergMacLaneHomotopy
public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.CofiberComparison
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeSequence
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeExactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy groups of the actual cofiber `C(Q p)` and the stable equivalence `C(Q p) ⟶ Hk`

* `bp`, `bdT`, `tg_qp`, `tg_bp`, **`exact_base`**, **`exact_cone`**, **`exact_bdry`**: `cofiberExactH`
  for `Q p : QHR ⟶ QHR`, transferred to true groups along `Φ0`;
* `tg_pi_qp`, `mp_injective0`, `qp_injective0`, **`T_Cp_zero`** (`π_q C(Q p) = 0` for `q ≠ 0`), `base_surj`;
* `residueHom_surjective`, `residueHom_eq_zero`, `quot_surjective0`, `quot_ker0`, `tg_base_gam0`,
  **`gam0_bijective0`** (`π₀ C(Q p) = R/p ≅ k`), **`gam0_bijective`**, **`gam0_WOmega`**: the comparison
  `C(Q p) ⟶ Hk` is a stable equivalence (`WOmega_of_piSeq`, `WOmega_iff_WOmega_omegaRep`);
* `gamLift_WOmega`: so is every lift to `QHk`.
-/

open CategoryTheory Limits MonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
  StableAdams.EilenbergMacLanePiZero StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

variable (p : ℕ) [Fact p.Prime]

/-- The base inclusion `QHR ⟶ C(Q p)`. -/
abbrev bp : cofRep.obj (HR p) ⟶ (Cp p).obj := attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (qp p)

/-- The actual boundary `π_{q+1} C(Q p) ⟶ π_q[QHR]`. -/
def bdT (q : ℤ) (c : T (q + 1) (Cp p).obj) : piH q (ob (Hom.Kq (HR p))) :=
  bdry q (cofBdry (A := Hom.Kq (HR p)) (B := Hom.Kq (HR p)) (qp p)) ((Φ0 (q + 1) (Cp p)).symm c)

theorem tg_qp (q : ℤ) (x : piH q (ob (Hom.Kq (HR p)))) :
    Φ0 q (Hom.Kq (HR p)) (pmap q (cofibrantToMonoidalHo.map (cofHom (X := Hom.Kq (HR p)) (Y := Hom.Kq (HR p)) (qp p))) x) =
      (trueGroups q).map (qp p) (Φ0 q (Hom.Kq (HR p)) x) := by
  rw [Φ0_natural, Hom.cofHom_hom]

theorem tg_bp (q : ℤ) (x : piH q (ob (Hom.Kq (HR p)))) :
    Φ0 q (Cp p) (pmap q (cofibrantToMonoidalHo.map (baseC (A := Hom.Kq (HR p)) (B := Hom.Kq (HR p)) (qp p))) x) =
      (trueGroups q).map (bp p) (Φ0 q (Hom.Kq (HR p)) x) := by
  rw [Φ0_natural, Hom.cofHom_hom]

set_option maxHeartbeats 1600000 in
/-- **Exactness at `π_q QHR ⟶ π_q C(Q p)`.** -/
theorem exact_base (q : ℤ) (y : T q (cofRep.obj (HR p))) :
    (trueGroups q).map (bp p) y = 0 ↔ ∃ x, (trueGroups q).map (qp p) x = y := by
  have h := (cofiberExactH (Hom.Kq (HR p)) (Hom.Kq (HR p)) (qp p) q).1 ((Φ0 q (Hom.Kq (HR p))).symm y)
  have e1 : (trueGroups q).map (bp p) y =
      Φ0 q (Cp p) (pmap q (cofibrantToMonoidalHo.map (baseC (A := Hom.Kq (HR p)) (B := Hom.Kq (HR p)) (qp p)))
        ((Φ0 q (Hom.Kq (HR p))).symm y)) := by
    rw [tg_bp, AddEquiv.apply_symm_apply]
  rw [e1, AddEquiv.map_eq_zero_iff, h]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Φ0 q (Hom.Kq (HR p)) x, by rw [← tg_qp, hx, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨x, hx⟩
    refine ⟨(Φ0 q _).symm x, ?_⟩
    apply (Φ0 q (Hom.Kq (HR p))).injective
    rw [tg_qp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hx]

set_option maxHeartbeats 1600000 in
/-- **Exactness at `π_{q+1} C(Q p)`.** -/
theorem exact_cone (q : ℤ) (c : T (q + 1) (Cp p).obj) (hc : bdT p q c = 0) :
    ∃ a, (trueGroups (q + 1)).map (bp p) a = c := by
  have h := (cofiberExactH (Hom.Kq (HR p)) (Hom.Kq (HR p)) (qp p) q).2.1
  obtain ⟨a, ha⟩ := (h ((Φ0 (q + 1) (Cp p)).symm c)).1 hc
  refine ⟨Φ0 (q + 1) (Hom.Kq (HR p)) a, ?_⟩
  rw [← tg_bp, ha, AddEquiv.apply_symm_apply]

set_option maxHeartbeats 1600000 in
/-- **The boundary lands in the kernel of `Q p`.** -/
theorem exact_bdry (q : ℤ) (c : T (q + 1) (Cp p).obj) :
    (trueGroups q).map (qp p) (Φ0 q (Hom.Kq (HR p)) (bdT p q c)) = 0 := by
  have h := (cofiberExactH (Hom.Kq (HR p)) (Hom.Kq (HR p)) (qp p) q).2.2
  rw [← tg_qp, (h (bdT p q c)).2 ⟨_, rfl⟩, map_zero]

/-! ### The homotopy groups of `C(Q p)` -/

theorem tg_pi_qp (q : ℤ) (x : T q (cofRep.obj (HR p))) :
    (trueGroups q).map (cofRepπ.app (HR p)) ((trueGroups q).map (qp p) x) =
      (trueGroups q).map (mp p) ((trueGroups q).map (cofRepπ.app (HR p)) x) := by
  have e := congrArg (fun f => (trueGroups q).map f x) (cofRepπ.naturality (mp p))
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at e
  exact e

/-- **Multiplication by `p` is injective on `π₀ HR = R`.** -/
theorem mp_injective0 : Function.Injective ((trueGroups 0).map (mp p)) := by
  intro a b h
  apply (coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)).injective
  have h' := congrArg (coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)) h
  rw [chart_mult, chart_mult] at h'
  exact mul_left_cancel₀ (StableAdams.ArithmeticFractureSquare.PLocal.pR_ne_zero p) h'

theorem qp_injective0 : Function.Injective ((trueGroups 0).map (qp p)) := by
  intro a b h
  have hb := Hom.trueGroups_bij (cofRepπ.app (HR p)) (q_WOmega _) 0
  apply hb.1
  apply mp_injective0 p
  rw [← tg_pi_qp, ← tg_pi_qp, h]

/-- **`π_q C(Q p) = 0` for `q ≠ 0`.** -/
theorem T_Cp_zero (q : ℤ) (hq : q ≠ 0) (c : T q (Cp p).obj) : c = 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by ring⟩
  have hb : bdT p q' c = 0 := by
    by_cases h0 : q' = 0
    · subst h0
      apply (Φ0 0 (Hom.Kq (HR p))).injective
      rw [map_zero]
      apply qp_injective0 p
      rw [exact_bdry, map_zero]
    · have := T_qcoef_subsingleton (StableAdams.ArithmeticFractureSquare.PLocal.R p) q' h0
      exact (Φ0 q' (Hom.Kq (HR p))).injective (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ := exact_cone p q' c hb
  have := T_qcoef_subsingleton (StableAdams.ArithmeticFractureSquare.PLocal.R p) (q' + 1) hq
  rw [Subsingleton.elim a 0, map_zero]

set_option maxHeartbeats 1600000 in
/-- Away from degree `1`, every class of `C(Q p)` comes from the base. -/
theorem base_surj (q : ℤ) (hq : q ≠ 1) (c : T q (Cp p).obj) : ∃ a, (trueGroups q).map (bp p) a = c := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by ring⟩
  have h0 : q' ≠ 0 := fun h => hq (by rw [h]; ring)
  have hs := T_qcoef_subsingleton (StableAdams.ArithmeticFractureSquare.PLocal.R p) q' h0
  exact exact_cone p q' c ((Φ0 q' (Hom.Kq (HR p))).injective (hs.elim _ _))

/-! ### The comparison is a stable equivalence -/

theorem residueHom_surjective : Function.Surjective (residueHom p) := fun y => by
  obtain ⟨z, rfl⟩ := (StableAdams.ArithmeticFractureSquare.PLocal.residueEquiv p).surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, rfl⟩

theorem residueHom_eq_zero (x : StableAdams.ArithmeticFractureSquare.PLocal.R p) (h : residueHom p x = 0) :
    ∃ a, x = StableAdams.ArithmeticFractureSquare.PLocal.pR p * a := by
  have h1 : Ideal.Quotient.mk (Ideal.span {StableAdams.ArithmeticFractureSquare.PLocal.pR p}) x = 0 :=
    (StableAdams.ArithmeticFractureSquare.PLocal.residueEquiv p).injective (h.trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  exact ⟨a, by rw [← ha, mul_comm]⟩

/-- On `π₀`, the actual quotient is surjective. -/
theorem quot_surjective0 : Function.Surjective ((trueGroups 0).map (coefficientQuotient p)) := fun y => by
  obtain ⟨r, hr⟩ := residueHom_surjective p (coefficientRingEquiv (ZMod p) y)
  refine ⟨(coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)).symm r, ?_⟩
  apply (coefficientRingEquiv (ZMod p)).injective
  rw [coefficientRingEquiv_quotient, RingEquiv.apply_symm_apply, hr]

/-- On `π₀`, the kernel of the quotient is the image of multiplication by `p`. -/
theorem quot_ker0 (b : T 0 (HR p)) (h : (trueGroups 0).map (coefficientQuotient p) b = 0) :
    ∃ b', (trueGroups 0).map (mp p) b' = b := by
  have h1 : residueHom p (coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p) b) = 0 := by
    rw [← coefficientRingEquiv_quotient, h, map_zero]
  obtain ⟨a, ha⟩ := residueHom_eq_zero p _ h1
  refine ⟨(coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)).symm a, ?_⟩
  apply (coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)).injective
  rw [chart_mult, RingEquiv.apply_symm_apply, ha]

theorem tg_base_gam0 (q : ℤ) (x : T q (cofRep.obj (HR p))) :
    (trueGroups q).map (gam0 p) ((trueGroups q).map (bp p) x) =
      (trueGroups q).map (coefficientQuotient p) ((trueGroups q).map (cofRepπ.app (HR p)) x) := by
  have e := congrArg (fun f => (trueGroups q).map f x) (base_gam0 p)
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at e
  exact e

set_option maxHeartbeats 1600000 in
/-- **On `π₀` the comparison `C(Q p) ⟶ Hk` is bijective** (`π₀ C(Q p) = R/p ≅ k`). -/
theorem gam0_bijective0 : Function.Bijective ((trueGroups 0).map (gam0 p)) := by
  have hπ := Hom.trueGroups_bij (cofRepπ.app (HR p)) (q_WOmega _) 0
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨a, rfl⟩ := base_surj p 0 (by norm_num) c
    rw [tg_base_gam0] at hc
    obtain ⟨b', hb'⟩ := quot_ker0 p _ hc
    obtain ⟨x', rfl⟩ := hπ.2 b'
    have hax : a = (trueGroups 0).map (qp p) x' := hπ.1 (by rw [tg_pi_qp, hb'])
    rw [hax]
    exact (exact_base p 0 _).2 ⟨x', rfl⟩
  · intro y
    obtain ⟨b, rfl⟩ := quot_surjective0 p y
    obtain ⟨x, rfl⟩ := hπ.2 b
    exact ⟨(trueGroups 0).map (bp p) x, tg_base_gam0 p 0 x⟩

/-- **The comparison induces isomorphisms on all true homotopy groups.** -/
theorem gam0_bijective (q : ℤ) : Function.Bijective ((trueGroups q).map (gam0 p)) := by
  by_cases hq : q = 0
  · subst hq; exact gam0_bijective0 p
  · have hk := T_coef_subsingleton (ZMod p) q hq
    refine ⟨fun a b _ => (T_Cp_zero p q hq a).trans (T_Cp_zero p q hq b).symm, fun y => ⟨0, hk.elim _ _⟩⟩

/-- **The comparison `C(Q p) ⟶ Hk` is a stable equivalence.** -/
theorem gam0_WOmega : WOmega (gam0 p) := by
  rw [WOmega_iff_WOmega_omegaRep]
  refine WOmega_of_piSeq _ fun q => ?_
  exact (ConcreteCategory.isIso_iff_bijective _).2 (gam0_bijective p q)

/-- **Every cofibrant lift `C(Q p) ⟶ QHk` of the comparison is a stable equivalence.** -/
theorem gamLift_WOmega (g : (Cp p).obj ⟶ cofRep.obj (Hk p)) (hg : g ≫ cofRepπ.app (Hk p) = gam0 p) : WOmega g :=
  WOmega.of_postcomp _ _ (q_WOmega _) (by rw [hg]; exact gam0_WOmega p)

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
