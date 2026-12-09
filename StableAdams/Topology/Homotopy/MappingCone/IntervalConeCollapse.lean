module

public import Aesop.BuiltinRules
public import StableAdams.Topology.Homotopy.MappingCone.IntervalCone
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.MappingCone.IntervalConeHEP
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Collapsing a contractible cone end
-/

open Topology Set unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

universe u v

namespace ConeTop

variable {U : Type u} {A : Type v} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-- The constant map `U ⟶ *` presenting `Σ^u U`. -/
abbrev toPt (U : Type u) [TopologicalSpace U] : C(U, Unit) := ContinuousMap.const U ()

/-- The collapse `q : M(f) ⟶ Σ^u U`. -/
def collapse : Cone f → Cone (toPt U) :=
  lift f (Sum.elim (fun _ => Cone.tip _) (Sum.elim (fun _ => coneEnd (toPt U) (Sum.inr ()))
      fun p => cyl (toPt U) p.1 p.2))
    (fun u => cyl_zero (toPt U) u) (fun u => cyl_one (toPt U) u)

lemma continuous_cyl : Continuous fun p : U × I => cyl f p.1 p.2 :=
  (continuous_mk f).comp (continuous_inr.comp continuous_inr)

lemma continuous_collapse : Continuous (collapse f) :=
  continuous_lift f (continuous_const.sumElim (continuous_const.sumElim (continuous_cyl (toPt U)))) _ _

/-- For a contraction `c` of `A` to `a₀`
starting at the identity, the collapse `q : M(f) ⟶ Σ^u U` (identity on the cylinder, `A ↦ v₊`) is a
pointed homotopy equivalence based at the tips, with inverse homotopies fixing the tips. -/
theorem contractible_cone_end_collapse (c : C(A × I, A)) (a₀ : A) (hc0 : ∀ a, c (a, 0) = a)
    (hc1 : ∀ a, c (a, 1) = a₀) :
    Continuous (collapse f) ∧ collapse f (Cone.tip f) = Cone.tip (toPt U) ∧
    (∀ a, collapse f (coneEnd f (Sum.inr a)) = coneEnd (toPt U) (Sum.inr ())) ∧
    (∀ u t, collapse f (cyl f u t) = cyl (toPt U) u t) ∧
    ∃ r : C(Cone (toPt U), Cone f), r (Cone.tip _) = Cone.tip f ∧
      (∃ K : C(Cone f × I, Cone f), (∀ x, K (x, 0) = x) ∧ (∀ x, K (x, 1) = r (collapse f x)) ∧
        ∀ s, K (Cone.tip f, s) = Cone.tip f) ∧
      (∃ L : C(Cone (toPt U) × I, Cone (toPt U)), (∀ y, L (y, 0) = y) ∧ (∀ y, L (y, 1) = collapse f (r y)) ∧
        ∀ s, L (Cone.tip _, s) = Cone.tip _) := by
  -- the homotopy on the ends: fixed at the tip, `c` on `A`
  let H : C((Unit ⊕ A) × I, Cone f) :=
    ⟨Sum.elim (fun _ : Unit × I => Cone.tip f) (fun p : A × I => coneEnd f (Sum.inr (c p))) ∘
      Homeomorph.sumProdDistrib, (continuous_const.sumElim ((continuous_coneEnd f).comp
        (continuous_inr.comp c.continuous))).comp Homeomorph.sumProdDistrib.continuous⟩
  have hH : ∀ e, H (e, 0) = ContinuousMap.id _ (coneEnd f e) := by
    rintro (⟨⟩ | a)
    · rfl
    · show coneEnd f (Sum.inr (c (a, 0))) = _; rw [hc0]; rfl
  obtain ⟨K, hK0, hKe⟩ := cone_end_hep f (ContinuousMap.id _) H hH
  have hKtip : ∀ s, K (Cone.tip f, s) = Cone.tip f := fun s => hKe (Sum.inl ()) s
  have hKA : ∀ a s, K (coneEnd f (Sum.inr a), s) = coneEnd f (Sum.inr (c (a, s))) := fun a s => hKe (Sum.inr a) s
  -- the inverse `r : Σ^u U ⟶ M(f)`
  let rPre : ConePre U Unit → Cone f :=
    Sum.elim (fun _ => Cone.tip f) (Sum.elim (fun _ => coneEnd f (Sum.inr a₀)) fun p => K (cyl f p.1 p.2, 1))
  have hr0 : ∀ u, rPre (Sum.inr (Sum.inr (u, 0))) = rPre (Sum.inl ()) := fun u => by
    show K (cyl f u 0, 1) = Cone.tip f; rw [cyl_zero, hKtip]
  have hr1 : ∀ u, rPre (Sum.inr (Sum.inr (u, 1))) = rPre (Sum.inr (Sum.inl ((toPt U) u))) := fun u => by
    show K (cyl f u 1, 1) = coneEnd f (Sum.inr a₀); rw [cyl_one, hKA, hc1]
  let r : C(Cone (toPt U), Cone f) := ⟨lift (toPt U) rPre hr0 hr1, continuous_lift (toPt U)
    (continuous_const.sumElim (continuous_const.sumElim (K.continuous.comp
      ((continuous_cyl f).prodMk continuous_const)))) hr0 hr1⟩
  have hrq : ∀ x, r (collapse f x) = K (x, 1) := by
    intro x
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    rcases p with ⟨⟩ | a | ⟨u, t⟩
    · exact (hKtip 1).symm
    · show coneEnd f (Sum.inr a₀) = K (coneEnd f (Sum.inr a), 1); rw [hKA, hc1]
    · rfl
  -- the homotopy on `Σ^u U`
  let φ : ConePre U Unit → ConePre U A :=
    Sum.elim (fun _ => Sum.inl ()) (Sum.elim (fun _ => Sum.inr (Sum.inl a₀)) fun p => Sum.inr (Sum.inr p))
  have hφc : Continuous φ := continuous_const.sumElim (continuous_const.sumElim (continuous_inr.comp continuous_inr))
  have hqφ : ∀ p, collapse f (mk f (φ p)) = mk (toPt U) p := by
    rintro (⟨⟩ | ⟨⟩ | ⟨u, t⟩) <;> rfl
  let Lpre : ConePre U Unit × I → Cone (toPt U) := fun p => collapse f (K (mk f (φ p.1), p.2))
  have hLc : Continuous Lpre := (continuous_collapse f).comp (K.continuous.comp
    (((continuous_mk f).comp (hφc.comp continuous_fst)).prodMk continuous_snd))
  let L0 : Cone (toPt U) × I → Cone (toPt U) := fun p =>
    lift (toPt U) (fun x s => Lpre (x, s)) (fun u => funext fun s => by
        show collapse f (K (cyl f u 0, s)) = collapse f (K (Cone.tip f, s)); rw [cyl_zero])
      (fun u => funext fun s => by
        show collapse f (K (cyl f u 1, s)) = collapse f (K (coneEnd f (Sum.inr a₀), s))
        rw [cyl_one, hKA, hKA]; rfl) p.1 p.2
  have hL0 : Continuous L0 := (isQuotientMap_mk (toPt U)).continuous_lift_prod_left (g := L0) hLc
  refine ⟨continuous_collapse f, rfl, fun a => rfl, fun u t => rfl, r, rfl, ⟨K, hK0, fun x => (hrq x).symm, hKtip⟩,
    ⟨⟨L0, hL0⟩, fun y => ?_, fun y => ?_, fun s => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep y
    show collapse f (K (mk f (φ p), 0)) = mk (toPt U) p
    rw [hK0]; exact hqφ p
  · obtain ⟨p, rfl⟩ := Quot.exists_rep y
    show collapse f (K (mk f (φ p), 1)) = collapse f (r (mk (toPt U) p))
    rw [← hqφ, hrq]
  · show collapse f (K (Cone.tip f, s)) = Cone.tip _
    rw [hKtip]; rfl

end ConeTop

end StableAdams.AlgebraicPermutativeCategories
