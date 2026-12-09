module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.CollapseUnionTwist
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.Fiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The retractive rigid quotient is trivial over simplices

With `W ⊆ Sing ∏_t V_t` the strict collapse fibre (`fibreW`, the preimage of `L` under the fibre inclusion) and
`QF = Sing ∏_t V_t / W` (`quotFibre`, the actual pushout collapsing `W` to the base point), the trivialization of
`E_A` descends to `φ_b : QF ⊗ Δ[m] ⟶ Q` over every base simplex `b`, and

* **`isPullback_quotTriv`**: `φ_b` exhibits `QF ⊗ Δ[m]` as the pullback of `Q ⟶ B` along `b : Δ[m] ⟶ B`;
* **`trivialOverSimplices_quotProj`**: `Q ⟶ B` is trivial over simplices with fibre `QF`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

instance (X : SSet.{0}) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- **The strict collapse fibre** `W ⊆ Sing ∏_t V_t`. -/
abbrev fibreW : (Untwist.singF (FibX n I A)).Subcomplex :=
  (collapseUnion I A).preimage ((rigidUntwist n I A).incl (y₀ n I))

theorem mem_fibreW_iff {k : ℕ} (σ : Untwist.singF (FibX n I A) _⦋k⦌) :
    σ ∈ (fibreW I A).obj (op ⦋k⦌) ↔ InFibreUnion I A (TopCat.toSSetObjEquivSet _ _ σ) := by
  change ((rigidUntwist n I A).incl (y₀ n I)).app _ σ ∈ (collapseUnion I A).obj _ ↔ _
  rw [(rigidUntwist n I A).incl_eq_twist (y₀ n I) σ (SimplexCategory.const _ _ 0)]
  exact twist_mem_collapseUnion_iff I A _ _ _

theorem twist_mem_iff {m k : ℕ} (b : BB I _⦋m⦌) (σ : Untwist.singF (FibX n I A) _⦋k⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    (rigidUntwist n I A).twist b (TopCat.toSSetObjEquivSet _ _ σ) θ ∈ (collapseUnion I A).obj (op ⦋k⦌) ↔
      σ ∈ (fibreW I A).obj (op ⦋k⦌) :=
  (twist_mem_collapseUnion_iff I A b _ θ).trans (mem_fibreW_iff I A σ).symm

/-- The collapse of `W` to the point. -/
abbrev toPt0 : (fibreW I A : SSet.{0}) ⟶ Δ[0] := SSet.const Untwist.v0

/-- **The quotient fibre** `QF = Sing ∏_t V_t / W`. -/
abbrev quotFibre : SSet.{0} := pushout (fibreW I A).ι (toPt0 I A)

variable {m : ℕ} (b : BB I _⦋m⦌)

theorem isPushout_tensor : IsPushout ((tensorRight Δ[m]).map (fibreW I A).ι) ((tensorRight Δ[m]).map (toPt0 I A))
    ((tensorRight Δ[m]).map (pushout.inl (fibreW I A).ι (toPt0 I A)))
    ((tensorRight Δ[m]).map (pushout.inr (fibreW I A).ι (toPt0 I A))) :=
  (IsPushout.of_hasPushout _ _).map (tensorRight Δ[m])

theorem quotTriv_w : (tensorRight Δ[m]).map (fibreW I A).ι ≫ ((rigidUntwist n I A).triv b ≫ quotMap I A) =
    (tensorRight Δ[m]).map (toPt0 I A) ≫
      (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm b ≫ quotSec I A) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  induction k using Opposite.rec with | op k =>
  obtain ⟨k⟩ := k
  change (quotMap I A).app _ ((rigidUntwist n I A).twist b (TopCat.toSSetObjEquivSet _ _ x.1.1)
      (SSet.stdSimplex.objEquiv x.2)) = (quotSec I A).app _ ((SSet.yonedaEquiv.symm b).app _ x.2)
  exact (quotMap_eq_quotSec_iff I A k _ _).2 ⟨(twist_mem_iff I A b x.1.1 _).2 x.1.2,
    (rigidUntwist n I A).proj_twist b _ _⟩

/-- **The trivialization of the quotient** `φ_b : QF ⊗ Δ[m] ⟶ Q`. -/
def quotTriv : quotFibre I A ⊗ Δ[m] ⟶ rigidQuot I A :=
  (isPushout_tensor I A).desc _ _ (quotTriv_w I A b)

theorem quotTriv_inl : (tensorRight Δ[m]).map (pushout.inl (fibreW I A).ι (toPt0 I A)) ≫ quotTriv I A b =
    (rigidUntwist n I A).triv b ≫ quotMap I A := (isPushout_tensor I A).inl_desc _ _ _

theorem quotTriv_inr : (tensorRight Δ[m]).map (pushout.inr (fibreW I A).ι (toPt0 I A)) ≫ quotTriv I A b =
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm b ≫ quotSec I A :=
  (isPushout_tensor I A).inr_desc _ _ _

theorem quotTriv_proj : quotTriv I A b ≫ quotProj I A =
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm b := by
  refine (isPushout_tensor I A).hom_ext ?_ ?_
  · rw [← Category.assoc, quotTriv_inl, Category.assoc, quotMap_proj]
    exact (rigidUntwist n I A).triv_w b
  · rw [← Category.assoc, quotTriv_inr, Category.assoc, Category.assoc, quotSec_proj, Category.comp_id]
    rfl

theorem quotFibre_cases {k : ℕ} (u : quotFibre I A _⦋k⦌) :
    (∃ σ, (pushout.inl (fibreW I A).ι (toPt0 I A)).app _ σ = u) ∨
      ∃ p, (pushout.inr (fibreW I A).ι (toPt0 I A)).app _ p = u :=
  Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout _ _).map ((evaluation _ _).obj (op ⦋k⦌))) u

theorem inr_eq {k : ℕ} (p p' : (Δ[0] : SSet.{0}) _⦋k⦌) :
    (pushout.inr (fibreW I A).ι (toPt0 I A)).app _ p = (pushout.inr (fibreW I A).ι (toPt0 I A)).app _ p' :=
  congrArg _ (SSet.stdSimplex.objEquiv.injective (Untwist.hom_zero_eq _ _))

theorem inl_eq_inr_of_mem {k : ℕ} {σ : Untwist.singF (FibX n I A) _⦋k⦌} (hσ : σ ∈ (fibreW I A).obj (op ⦋k⦌))
    (p : (Δ[0] : SSet.{0}) _⦋k⦌) :
    (pushout.inl (fibreW I A).ι (toPt0 I A)).app _ σ = (pushout.inr (fibreW I A).ι (toPt0 I A)).app _ p := by
  have h := congrArg (fun φ => φ.app (op ⦋k⦌) ⟨σ, hσ⟩) (pushout.condition (f := (fibreW I A).ι) (g := toPt0 I A))
  exact h.trans (inr_eq I A _ _)

theorem quotTriv_app_inl {k : ℕ} (σ : Untwist.singF (FibX n I A) _⦋k⦌) (θ : (Δ[m] : SSet.{0}) _⦋k⦌) :
    (quotTriv I A b).app _ ((pushout.inl (fibreW I A).ι (toPt0 I A)).app _ σ, θ) =
      (quotMap I A).app _ ((rigidUntwist n I A).twist b (TopCat.toSSetObjEquivSet _ _ σ)
        (SSet.stdSimplex.objEquiv θ)) :=
  congrArg (fun φ => φ.app (op ⦋k⦌) (σ, θ)) (quotTriv_inl I A b)

theorem quotTriv_app_inr {k : ℕ} (p : (Δ[0] : SSet.{0}) _⦋k⦌) (θ : (Δ[m] : SSet.{0}) _⦋k⦌) :
    (quotTriv I A b).app _ ((pushout.inr (fibreW I A).ι (toPt0 I A)).app _ p, θ) =
      (quotSec I A).app _ ((SSet.yonedaEquiv.symm b).app _ θ) :=
  congrArg (fun φ => φ.app (op ⦋k⦌) (p, θ)) (quotTriv_inr I A b)

/-- **`QF ⊗ Δ[m]` is the pullback of `Q ⟶ B` along the base simplex.** -/
theorem isPullback_quotTriv : IsPullback (quotTriv I A b) (CartesianMonoidalCategory.snd _ _) (quotProj I A)
    (SSet.yonedaEquiv.symm b) := by
  refine ⟨⟨quotTriv_proj I A b⟩, ⟨evaluationJointlyReflectsLimits _ fun k => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ (quotTriv_proj I A b)).2 ?_
  induction k using Opposite.rec with | op k =>
  obtain ⟨k⟩ := k
  refine ((Types.isPullback_iff _ _ _ _).2 ⟨by rw [← Functor.map_comp, ← Functor.map_comp,
    quotTriv_proj I A b], ?_, ?_⟩).isLimit
  · rintro ⟨u, θ⟩ ⟨u', θ'⟩ ⟨h1, h2⟩
    change θ = θ' at h2
    subst h2
    refine Prod.ext ?_ rfl
    change (quotTriv I A b).app _ (u, θ) = (quotTriv I A b).app _ (u', θ) at h1
    change u = u'
    rcases quotFibre_cases I A u with ⟨σ, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases quotFibre_cases I A u' with ⟨σ', rfl⟩ | ⟨p', rfl⟩
    · rw [quotTriv_app_inl, quotTriv_app_inl, quotMap_eq_iff] at h1
      rcases h1 with h | ⟨hσ, hσ', -⟩
      · rw [(TopCat.toSSetObjEquivSet _ _).injective ((rigidUntwist n I A).twist_injective b _ h)]
      · rw [inl_eq_inr_of_mem I A ((twist_mem_iff I A b σ _).1 hσ) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)),
          inl_eq_inr_of_mem I A ((twist_mem_iff I A b σ' _).1 hσ') (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))]
    · rw [quotTriv_app_inl, quotTriv_app_inr, quotMap_eq_quotSec_iff] at h1
      exact inl_eq_inr_of_mem I A ((twist_mem_iff I A b σ _).1 h1.1) p'
    · rw [quotTriv_app_inl, quotTriv_app_inr, eq_comm, quotMap_eq_quotSec_iff] at h1
      exact (inl_eq_inr_of_mem I A ((twist_mem_iff I A b σ' _).1 h1.1) p).symm
    · exact inr_eq I A p p'
  · intro z θ hz
    change (quotProj I A).app _ z = (SSet.yonedaEquiv.symm b).app _ θ at hz
    rcases Types.eq_or_eq_of_isPushout (isPushout_level I A k) z with ⟨e, rfl⟩ | ⟨b', rfl⟩
    · have he : (rigidUntwist n I A).proj.app _ e = (BB I).map (SSet.stdSimplex.objEquiv θ).op b := by
        have := congrArg (fun φ => φ.app (op ⦋k⦌) e) (quotMap_proj I A)
        exact this.symm.trans hz
      refine ⟨((pushout.inl (fibreW I A).ι (toPt0 I A)).app _
        ((TopCat.toSSetObjEquivSet _ _).symm ((rigidUntwist n I A).untw b (SSet.stdSimplex.objEquiv θ) e)), θ), ?_, rfl⟩
      change (quotTriv I A b).app _ _ = _
      rw [quotTriv_app_inl, Equiv.apply_symm_apply, (rigidUntwist n I A).twist_untw b _ e he]
    · have hb : b' = (SSet.yonedaEquiv.symm b).app _ θ := by
        have := congrArg (fun φ => φ.app (op ⦋k⦌) b') (quotSec_proj I A)
        exact this.symm.trans hz
      refine ⟨((pushout.inr (fibreW I A).ι (toPt0 I A)).app _
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)), θ), ?_, rfl⟩
      change (quotTriv I A b).app _ _ = _
      rw [quotTriv_app_inr, hb]

/-- **The retractive rigid quotient is trivial over simplices**, with fibre `QF = Sing ∏_t V_t / W`. -/
theorem trivialOverSimplices_quotProj : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices (quotProj I A) := by
  intro m τ
  obtain ⟨b, rfl⟩ : ∃ b, SSet.yonedaEquiv.symm b = τ := ⟨SSet.yonedaEquiv τ, Equiv.symm_apply_apply _ _⟩
  have h := isPullback_quotTriv I A b
  exact ⟨quotFibre I A, h.isoPullback.symm, h.isoPullback_inv_snd⟩

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
