module

public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.OpenPieces
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOpenGluing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak-equivalence gluing for double mapping cylinders and closed HEP pushouts

(`closed-hep-pushout-weak-equivalence-gluing`.)

A strict map from the span `X ← A ⊂ B` to `X' ← A' ⊂ B'` (`A`, `A'` closed) consists of
`φX : X → X'`, `φB : B → B'` with `φB(A) ⊂ A'` and `φX ∘ a = a' ∘ φA`.

* `dcylMap`: the induced map of ordinary double mapping cylinders;
* **`isWeak_dcylMap`**: if `φX`, `φA`, `φB` are weak homotopy equivalences, so is `dcylMap`
  (two-open-set gluing over `{ht < 2/3}`, `{ht > 1/3}`; no homotopy inverse of a vertex map is used);
* `pushMap`: the induced map of ordinary pushouts;
* **`isWeak_pushMap`**: if moreover `A ⊂ B`, `A' ⊂ B'` are closed HEP inclusions, the map of
  ordinary pushouts is a weak homotopy equivalence (collapse and two-out-of-three).
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels Topology

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- A weak equivalence `f ∘ e` with `e` a weak equivalence. -/
theorem isWeak_of_square {P Q R S : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace S] {g : C(Q, S)} {e : C(P, Q)} {e' : C(R, S)} {φ : C(P, R)}
    (hsq : g.comp e = e'.comp φ) (he : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence e)
    (he' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence e') (hφ : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence φ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence g := by
  have : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (g.comp e) := hsq ▸ he'.comp hφ
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right he this

/-- The homeomorphism of subtypes of equal sets. -/
def subtypeCongr {Y : Type*} [TopologicalSpace Y] {S T : Set Y} (h : S = T) : S ≃ₜ T :=
  Homeomorph.setCongr h

variable {X B X' B' : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace X']
  [TopologicalSpace B'] {A : Set B} {A' : Set B'} (a : C(A, X)) (a' : C(A', X'))
  (φX : C(X, X')) (φB : C(B, B')) (hφA : ∀ x ∈ A, φB x ∈ A')
  (hcomm : ∀ x : A, φX (a x) = a' ⟨φB x, hφA x.1 x.2⟩)

/-- The induced map `A → A'`. -/
def φAmap : C(A, A') := ⟨fun x => ⟨φB x, hφA x.1 x.2⟩, Continuous.subtype_mk
  (φB.continuous.comp continuous_subtype_val) _⟩

include hcomm

/-- The map on `X ∪ A × I`. -/
def cylNMap : C(cylN a, cylN a') :=
  ⟨Pushout.desc (fun p : A × I => Pushout.inB (a0 a') (φAmap φB hφA p.1, p.2))
      (fun x => Pushout.inX (a0 a') (φX x)) fun p => by
      obtain ⟨⟨x, s⟩, hs⟩ := p
      change s = 0 at hs
      subst hs
      change Pushout.inB (a0 a') ((φAmap φB hφA x, 0) : A' × I) = Pushout.inX (a0 a') (φX (a x))
      rw [hcomm x]
      exact Pushout.inB_eq_inX (f := a0 a') ⟨(φAmap φB hφA x, 0), rfl⟩,
    Pushout.continuous_of ((Pushout.inB (a0 a')).continuous.comp
      (((φAmap φB hφA).continuous.comp continuous_fst).prodMk continuous_snd))
      ((Pushout.inX (a0 a')).continuous.comp φX.continuous)⟩

/-- **The induced map of double mapping cylinders.** -/
def dcylMap : C(dcyl a, dcyl a') :=
  ⟨Pushout.desc (fun b => ιB a' (φB b)) (fun n => Pushout.inX (a1 a') (cylNMap a a' φX φB hφA hcomm n))
      fun x => by
        change ιB a' (φB x) = cyl a' (φAmap φB hφA x, 1)
        rw [cyl_one]; rfl,
    Pushout.continuous_of ((ιB a').continuous.comp φB.continuous)
      ((Pushout.inX (a1 a')).continuous.comp (cylNMap a a' φX φB hφA hcomm).continuous)⟩

@[simp] theorem dcylMap_ιX (x : X) : dcylMap a a' φX φB hφA hcomm (ιX a x) = ιX a' (φX x) := rfl
@[simp] theorem dcylMap_ιB (b : B) : dcylMap a a' φX φB hφA hcomm (ιB a b) = ιB a' (φB b) := rfl
@[simp] theorem dcylMap_cyl (p : A × I) :
    dcylMap a a' φX φB hφA hcomm (cyl a p) = cyl a' (φAmap φB hφA p.1, p.2) := rfl

theorem ht_dcylMap (q : dcyl a) : ht a' (dcylMap a a' φX φB hφA hcomm q) = ht a q := by
  induction q using dcyl_ind with
  | hX x => rfl
  | hC p => rfl
  | hB b => rfl

theorem preimage_Ulow : dcylMap a a' φX φB hφA hcomm ⁻¹' Ulow a' = Ulow a := by
  ext q; simp only [mem_preimage, Ulow, mem_ofPred_eq, ht_dcylMap]

theorem preimage_Vhigh : dcylMap a a' φX φB hφA hcomm ⁻¹' Vhigh a' = Vhigh a := by
  ext q; simp only [mem_preimage, Vhigh, mem_ofPred_eq, ht_dcylMap]

theorem preimage_UV : dcylMap a a' φX φB hφA hcomm ⁻¹' (Ulow a' ∩ Vhigh a') = Ulow a ∩ Vhigh a := by
  rw [preimage_inter, preimage_Ulow, preimage_Vhigh]

variable (hA : IsClosed A) (hA' : IsClosed A')
  (hwX : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence φX)
  (hwA : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (φAmap φB hφA))
  (hwB : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence φB)

include hA hA' hwX hwA hwB

/-- **Weak invariance of double mapping cylinders.** -/
theorem isWeak_dcylMap :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (dcylMap a a' φX φB hφA hcomm) := by
  set F := dcylMap a a' φX φB hφA hcomm
  refine two_open_weak F (isOpen_Ulow a') (isOpen_Vhigh a') (Ulow_union_Vhigh a') ?_ ?_ ?_
  · -- over U
    let e := subtypeCongr (preimage_Ulow a a' φX φB hφA hcomm).symm
    refine isWeak_of_square (e := (e : C(Ulow a, F ⁻¹' Ulow a')).comp (heX a hA).toFun)
      (e' := (heX a' hA').toFun) (φ := φX) ?_ ?_ (isWeak_of_homotopyEquiv _) hwX
    · ext x; rfl
    · exact (isWeak_of_homeomorph e).comp (isWeak_of_homotopyEquiv _)
  · -- over V
    let e := subtypeCongr (preimage_Vhigh a a' φX φB hφA hcomm).symm
    refine isWeak_of_square (e := (e : C(Vhigh a, F ⁻¹' Vhigh a')).comp (heB a hA).toFun)
      (e' := (heB a' hA').toFun) (φ := φB) ?_ ?_ (isWeak_of_homotopyEquiv _) hwB
    · ext x; rfl
    · exact (isWeak_of_homeomorph e).comp (isWeak_of_homotopyEquiv _)
  · -- over U ∩ V
    let e := subtypeCongr (preimage_UV a a' φX φB hφA hcomm).symm
    let φAJ : C(A × midJ, A' × midJ) := (φAmap φB hφA).prodMap (ContinuousMap.id midJ)
    refine isWeak_of_square (e := (e : C(↥(Ulow a ∩ Vhigh a), F ⁻¹' (Ulow a' ∩ Vhigh a'))).comp
      (homeoUV a hA : C(A × midJ, ↥(Ulow a ∩ Vhigh a))))
      (e' := (homeoUV a' hA' : C(A' × midJ, ↥(Ulow a' ∩ Vhigh a')))) (φ := φAJ) ?_ ?_
      (isWeak_of_homeomorph _) (isWeak_prodMap hwA StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id)
    · ext x; rfl
    · exact (isWeak_of_homeomorph e).comp (isWeak_of_homeomorph _)

omit hA hA' hwX hwA hwB in
/-- **The induced map of ordinary pushouts.** -/
def pushMap : C(pushP a, pushP a') :=
  ⟨Pushout.desc (fun b => Pushout.inB a' (φB b)) (fun x => Pushout.inX a' (φX x)) fun x => by
      change Pushout.inB a' (φB x) = Pushout.inX a' (φX (a x))
      rw [hcomm x]
      exact Pushout.inB_eq_inX (f := a') ⟨φB x, hφA x.1 x.2⟩,
    Pushout.continuous_of ((Pushout.inB a').continuous.comp φB.continuous)
      ((Pushout.inX a').continuous.comp φX.continuous)⟩

omit hA hA' hwX hwA hwB in
theorem collapse_square :
    (dcCollapse a').comp (dcylMap a a' φX φB hφA hcomm) =
      (pushMap a a' φX φB hφA hcomm).comp (dcCollapse a) := by
  ext q
  induction q using dcyl_ind with
  | hX x => rfl
  | hC p => rfl
  | hB b => rfl

/-- **Weak invariance of closed HEP pushouts.** -/
theorem isWeak_pushMap (hH : IsClosedHEP.{u} A) (hH' : IsClosedHEP.{u} A') :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (pushMap a a' φX φB hφA hcomm) :=
  isWeak_of_square (collapse_square a a' φX φB hφA hcomm).symm (isWeak_collapse a hH)
    (isWeak_collapse a' hH') (isWeak_dcylMap a a' φX φB hφA hcomm hA hA' hwX hwA hwB)

end StableAdams.SimplicialSpaceRealization
