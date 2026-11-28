module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.Naturality
public import StableAdams.Topology.Homotopy.Cofibration.Pushout
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.DegreewiseSmash
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Separation: the mapping cone is a closed-HEP pushout

* `endpointNDR`: explicit regular NDR data for the endpoint pair `∂I ⊂ I`
  (`u(x) = min(1, 3 min(x, 1-x))`, `h(x,t) = clamp((x - ½)(1 + 3t) + ½)`), hence
  `isClosedHEP_endpoints` in the local HEP model (`StableAdams.ArithmeticFractureSquare.NDR`).
* `mconePushoutHomeo`: `M(f)` is homeomorphic to the ordinary pushout
  `(I × U) ⊔_{∂I × U} (* ⊔ A)` of the attaching map `(0,u) ↦ *`, `(1,u) ↦ f u`.
* **`t2Space_mcone`**: for Hausdorff `U, A` the mapping cone is Hausdorff (`t2Space_pushout`; no
  compactness of any subspace is used).
-/

noncomputable section

open Topology unitInterval Set StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.Telescope (projI_of_one_le projI_of_nonpos)

universe u

namespace StableAdams.SimplicialSpaceRealization

theorem projI_eq_zero_iff_le {z : ℝ} : projI z = 0 ↔ z ≤ 0 := by
  refine ⟨fun h => ?_, projI_of_nonpos⟩
  by_contra hz
  push Not at hz
  have : ((projI z : I) : ℝ) = min 1 z := by
    simp [projI, Set.projIcc, hz.le]
  rw [h] at this
  simp at this
  rcases le_total 1 z with h1 | h1
  · rw [min_eq_left h1] at this; norm_num at this
  · rw [min_eq_right h1] at this; linarith

theorem projI_lt_one {z : ℝ} (h : projI z < 1) : z < 1 := by
  by_contra hz
  push Not at hz
  rw [projI_of_one_le hz] at h
  exact lt_irrefl _ h

theorem coe_projI_of_mem {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : ((projI z : I) : ℝ) = z := by
  simp [projI, Set.projIcc, h0, h1]

/-- The endpoints `∂I = {0, 1}`. -/
def endpoints : Set I := {t | t = 0 ∨ t = 1}

/-- **Regular NDR data for the endpoint inclusion `∂I ⊂ I`.** -/
def endpointNDR : NDRPair endpoints where
  u := ⟨fun x => projI (3 * min (x : ℝ) (1 - x)), by fun_prop⟩
  h := ⟨fun p => projI (((p.1 : ℝ) - 1 / 2) * (1 + 3 * p.2) + 1 / 2), by fun_prop⟩
  preimage_zero := by
    ext x
    change projI _ = 0 ↔ x = 0 ∨ x = 1
    rw [projI_eq_zero_iff_le]
    have h0 := x.2.1
    have h1 := x.2.2
    constructor
    · intro h
      rcases le_total (x : ℝ) (1 - x) with hm | hm
      · rw [min_eq_left hm] at h
        exact Or.inl (Subtype.ext (show (x : ℝ) = 0 by linarith))
      · rw [min_eq_right hm] at h
        exact Or.inr (Subtype.ext (show (x : ℝ) = 1 by linarith))
    · rintro (rfl | rfl) <;> simp
  h_zero x := projI_eq (by simp)
  h_fix a ha t := by
    rcases ha with rfl | rfl
    · exact projI_of_nonpos (by simp; nlinarith [t.2.1])
    · exact projI_of_one_le (by simp; nlinarith [t.2.1])
  h_mem x t hu ht := by
    change projI _ < 1 at hu
    change projI _ ≤ t at ht
    have hm0 : 0 ≤ 3 * min (x : ℝ) (1 - x) := by
      have := x.2.1; have := x.2.2
      exact mul_nonneg (by norm_num) (le_min (by linarith) (by linarith))
    have hu' := projI_lt_one hu
    have ht' : 3 * min (x : ℝ) (1 - x) ≤ t := by
      have := ht
      rw [← Subtype.coe_le_coe, coe_projI_of_mem hm0 hu'.le] at this
      exact this
    have hx0 := x.2.1
    have hx1 := x.2.2
    have ht0 := t.2.1
    change projI _ = 0 ∨ projI _ = 1
    rcases le_total (x : ℝ) (1 - x) with hm | hm
    · rw [min_eq_left hm] at hu' ht'
      left
      apply projI_of_nonpos
      nlinarith
    · rw [min_eq_right hm] at hu' ht'
      right
      apply projI_of_one_le
      nlinarith

end StableAdams.SimplicialSpaceRealization

namespace StableAdams.SimplicialSpaceRealization

open StableAdams.ArithmeticFractureSquare.NDR

theorem isClosedHEP_endpoints : IsClosedHEP.{u} endpoints := endpointNDR.isClosedHEP

section Cone

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-- The attaching subspace `∂I × U ⊂ I × U`. -/
abbrev attSet : Set (I × U) := endpoints ×ˢ (univ : Set U)

theorem isClosedHEP_attSet : IsClosedHEP.{u} (attSet (U := U)) :=
  hep_prod_right (Y := U) isClosedHEP_endpoints

/-- The attaching map `(0,u) ↦ *`, `(1,u) ↦ f u`. -/
def attMap : C(attSet (U := U), Unit ⊕ A) where
  toFun p := if ((p.1.1 : I) : ℝ) < 1 / 2 then Sum.inl () else Sum.inr (f p.1.2)
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    rcases p.2.1 with h0 | h1
    · have hev : ∀ᶠ q in 𝓝 p, (if ((q.1.1 : I) : ℝ) < 1 / 2 then Sum.inl () else
          Sum.inr (f q.1.2) : Unit ⊕ A) = Sum.inl () := by
        have : IsOpen {q : attSet (U := U) | ((q.1.1 : I) : ℝ) < 1 / 2} :=
          isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
            continuous_const
        filter_upwards [this.mem_nhds (by norm_num [h0])] with q hq
        rw [ite_eq_left hq]
      exact (continuousAt_const.congr (hev.mono fun q hq => hq.symm))
    · have hev : ∀ᶠ q in 𝓝 p, (if ((q.1.1 : I) : ℝ) < 1 / 2 then Sum.inl () else
          Sum.inr (f q.1.2) : Unit ⊕ A) = Sum.inr (f q.1.2) := by
        have : IsOpen {q : attSet (U := U) | 1 / 2 < ((q.1.1 : I) : ℝ)} :=
          isOpen_lt continuous_const
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        filter_upwards [this.mem_nhds (by norm_num [h1])] with q hq
        rw [ite_eq_right (not_lt.2 hq.le)]
      refine ContinuousAt.congr ?_ (hev.mono fun q hq => hq.symm)
      exact (continuous_inr.comp (f.continuous.comp (continuous_snd.comp
        continuous_subtype_val))).continuousAt

theorem attMap_zero (x : U) (h) : attMap f ⟨(0, x), h⟩ = Sum.inl () := by
  simp [attMap]

theorem attMap_one (x : U) (h) : attMap f ⟨(1, x), h⟩ = Sum.inr (f x) := by
  simp [attMap]; norm_num

/-- The reindexing of summands. -/
def pushSumFun : (I × U) ⊕ (Unit ⊕ A) → Unit ⊕ A ⊕ (U × I)
  | .inl (τ, x) => .inr (.inr (x, τ))
  | .inr (.inl _) => .inl ()
  | .inr (.inr a) => .inr (.inl a)

/-- Its inverse. -/
def pushSumInv : Unit ⊕ A ⊕ (U × I) → (I × U) ⊕ (Unit ⊕ A)
  | .inl _ => .inr (.inl ())
  | .inr (.inl a) => .inr (.inr a)
  | .inr (.inr (x, τ)) => .inl (τ, x)

/-- The reindexing homeomorphism. -/
def pushSumHomeo : (I × U) ⊕ (Unit ⊕ A) ≃ₜ Unit ⊕ A ⊕ (U × I) where
  toFun := pushSumFun
  invFun := pushSumInv
  left_inv p := by rcases p with ⟨τ, x⟩ | ⟨⟨⟩⟩ | a <;> rfl
  right_inv p := by rcases p with ⟨⟨⟩⟩ | a | ⟨x, τ⟩ <;> rfl
  continuous_toFun := continuous_sum_dom.2 ⟨continuous_inr.comp (continuous_inr.comp
    (continuous_snd.prodMk continuous_fst)), continuous_sum_dom.2 ⟨continuous_const,
      continuous_inr.comp continuous_inl⟩⟩
  continuous_invFun := continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2
    ⟨continuous_inr.comp continuous_inr, continuous_inl.comp
      (continuous_snd.prodMk continuous_fst)⟩⟩

/-- **`M(f)` is the ordinary pushout `(I × U) ⊔_{∂I × U} (* ⊔ A)`.** -/
def mconePushoutHomeo : Pushout (attMap f) ≃ₜ MCone f :=
  quotHomeo pushSumHomeo fun p q => by
    constructor
    · rintro ⟨⟨⟨τ, x⟩, hτ⟩, rfl, rfl⟩
      rcases hτ.1 with rfl | rfl
      · rw [attMap_zero]; exact MRel.zero x
      · rw [attMap_one]; exact MRel.one x
    · intro h
      change MRel f (pushSumFun p) (pushSumFun q) at h
      rcases p with ⟨τ, x⟩ | ⟨⟨⟩⟩ | a <;> rcases q with ⟨τ', x'⟩ | ⟨⟨⟩⟩ | a' <;>
        simp only [pushSumFun] at h <;> cases h
      · exact ⟨⟨(0, x), (show ((0 : I), x).1 ∈ endpoints from Or.inl rfl), trivial⟩, rfl,
          congrArg Sum.inr (attMap_zero f x _).symm⟩
      · exact ⟨⟨(1, x), (show ((1 : I), x).1 ∈ endpoints from Or.inr rfl), trivial⟩, rfl,
          congrArg Sum.inr (attMap_one f x _).symm⟩

/-- **The mapping cone of a map of Hausdorff spaces is Hausdorff.** -/
theorem t2Space_mcone [T2Space U] [T2Space A] : T2Space (MCone f) := by
  haveI : T2Space (Pushout (attMap f)) := Pushout.t2Space_pushout isClosedHEP_attSet
  exact (mconePushoutHomeo f).symm.isEmbedding.t2Space

end Cone

end StableAdams.SimplicialSpaceRealization

namespace StableAdams.SimplicialSpaceRealization

open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest

/-! ### NDR data: transport, clopen sets, empty sets -/

/-- NDR data transport along a homeomorphism. -/
def ndrTransfer {P P' : Type u} [TopologicalSpace P] [TopologicalSpace P'] {S : Set P}
    (D : NDRPair S) (φ : P ≃ₜ P') : NDRPair (φ.symm ⁻¹' S) where
  u := D.u.comp ⟨φ.symm, φ.symm.continuous⟩
  h := ⟨fun q => φ (D.h (φ.symm q.1, q.2)),
    φ.continuous.comp (D.h.continuous.comp ((φ.symm.continuous.comp continuous_fst).prodMk
      continuous_snd))⟩
  preimage_zero := by
    ext q
    simp only [ContinuousMap.comp_apply, mem_preimage, mem_singleton_iff]
    exact D.u_eq_zero_iff _
  h_zero q := by simp [D.h_zero]
  h_fix q hq t := by
    change φ (D.h (φ.symm q, t)) = q
    rw [D.h_fix _ hq]; simp
  h_mem q t h1 ht := by
    change φ.symm (φ (D.h (φ.symm q, t))) ∈ S
    rw [Homeomorph.symm_apply_apply]
    exact D.h_mem _ t h1 ht

theorem isClosedHEP_transfer {P P' : Type u} [TopologicalSpace P] [TopologicalSpace P'] {S : Set P}
    (hS : IsClosedHEP.{u} S) (φ : P ≃ₜ P') : IsClosedHEP.{u} (φ.symm ⁻¹' S) :=
  (ndrTransfer (ndr_of_closed_hep hS).some φ).isClosedHEP

/-- NDR data for a clopen subset. -/
def clopenNDR {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsClopen S) : NDRPair S where
  u := ⟨fun x => by classical exact if x ∈ S then 0 else 1, by
    classical
    refine continuous_if (fun a ha => ?_) continuousOn_const continuousOn_const
    rw [show {x | x ∈ S} = S from rfl, hS.frontier_eq] at ha
    exact absurd ha (Set.notMem_empty a)⟩
  h := ⟨fun q => q.1, continuous_fst⟩
  preimage_zero := by
    classical
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  h_zero _ := rfl
  h_fix _ _ _ := rfl
  h_mem x t h1 _ := by
    classical
    by_contra hx
    change (if x ∈ S then (0 : I) else 1) < 1 at h1
    rw [ite_eq_right (show x ∉ S from hx)] at h1
    exact lt_irrefl _ h1

/-! ### The cone tip -/

section Tip

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

theorem isClosedHEP_mcBase : IsClosedHEP.{u} ({mcBase} : Set (MCone f)) := by
  let P := Pushout (attMap f)
  have hold := (Pushout.pushout_isClosedHEP (f := attMap f) isClosedHEP_attSet).2.2
  have hemb := Pushout.isClosedEmbedding_inX (f := attMap f) isClosedHEP_attSet.1
  let φ : (Unit ⊕ A) ≃ₜ Set.range (Pushout.inX (attMap f)) := hemb.isEmbedding.toHomeomorph
  have hset : ({Sum.inl ()} : Set (Unit ⊕ A)) = Set.range Sum.inl := by
    ext x
    simp only [mem_singleton_iff, Set.mem_range]
    constructor
    · rintro rfl; exact ⟨(), rfl⟩
    · rintro ⟨⟨⟩, rfl⟩; rfl
  let D0 : NDRPair ({Sum.inl ()} : Set (Unit ⊕ A)) := hset ▸ clopenNDR isClopen_range_inl
  have htipB : IsClosedHEP.{u}
      (Subtype.val ⁻¹' {Pushout.inX (attMap f) (Sum.inl ())} : Set (Set.range (Pushout.inX (attMap f)))) := by
    have h : IsClosedHEP.{u} (φ.symm ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ A))) :=
      (ndrTransfer D0 φ).isClosedHEP
    convert h using 1
    ext p
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hp
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext hp
    · intro hp
      rw [Homeomorph.symm_apply_eq] at hp
      rw [hp]
      rfl
  have htip : IsClosedHEP.{u} ({Pushout.inX (attMap f) (Sum.inl ())} : Set P) :=
    isClosedHEP_trans (by simp) hold htipB
  have h := isClosedHEP_transfer htip (mconePushoutHomeo f)
  convert h using 1
  ext m
  simp only [mem_preimage, mem_singleton_iff]
  rw [Homeomorph.symm_apply_eq]
  constructor
  · rintro rfl; rfl
  · intro hm; rw [hm]; rfl

end Tip

end StableAdams.SimplicialSpaceRealization

namespace StableAdams.SimplicialSpaceRealization

open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest

/-! ### The fat wedge is closed HEP -/

/-- The fat wedge in an ordinary product. -/
def fatWedgeO {κ : Type} (X : κ → Type u) (b : ∀ j, X j) : Set (∀ j, X j) := {x | ∃ j, x j = b j}

/-- NDR data for the empty set. -/
def emptyNDR (P : Type*) [TopologicalSpace P] : NDRPair (∅ : Set P) where
  u := ⟨fun _ => 1, continuous_const⟩
  h := ⟨fun q => q.1, continuous_fst⟩
  preimage_zero := by ext; simp
  h_zero _ := rfl
  h_fix _ h _ := absurd h (Set.notMem_empty _)
  h_mem _ _ h1 _ := absurd h1 (lt_irrefl _)

theorem isClosedHEP_fatWedgeO_fin : ∀ (n : ℕ) (X : Fin n → Type u) [∀ j, TopologicalSpace (X j)]
    (b : ∀ j, X j), (∀ j, IsClosedHEP.{u} ({b j} : Set (X j))) →
      IsClosedHEP.{u} (fatWedgeO X b)
  | 0, X, _, b, _ => by
    have : fatWedgeO X b = ∅ := by ext x; simp [fatWedgeO]
    rw [this]; exact (emptyNDR _).isClosedHEP
  | n + 1, X, _, b, hb => by
    have ih := isClosedHEP_fatWedgeO_fin n (fun i => X i.succ) (fun i => b i.succ) fun i => hb _
    have hu := ndr_prod_union (hb 0) ih
    have h := isClosedHEP_transfer hu (piFinSuccHomeomorph X).symm
    convert h using 1
    ext x
    simp only [fatWedgeO, Set.mem_ofPred_eq, mem_preimage, Homeomorph.symm_symm, coordUnion,
      Set.mem_union, Set.mem_prod, mem_singleton_iff, Set.mem_univ, and_true, true_and]
    exact Fin.exists_fin_succ

theorem isClosedHEP_fatWedgeO {κ : Type} [Fintype κ] (X : κ → Type u) [∀ j, TopologicalSpace (X j)]
    (b : ∀ j, X j) (hb : ∀ j, IsClosedHEP.{u} ({b j} : Set (X j))) :
    IsClosedHEP.{u} (fatWedgeO X b) := by
  let e := (Fintype.equivFin κ).symm
  have h0 := isClosedHEP_fatWedgeO_fin _ (fun i => X (e i)) (fun i => b (e i)) fun i => hb _
  have h := isClosedHEP_transfer h0 (Homeomorph.piCongrLeft (Y := X) e)
  convert h using 1
  ext x
  simp only [fatWedgeO, Set.mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e.symm j, ?_⟩
    change (Homeomorph.piCongrLeft (Y := X) e).symm x (e.symm j) = b (e (e.symm j))
    rw [Homeomorph.piCongrLeft_symm_apply]
    have key : ∀ k, k = j → x k = b k := by rintro k rfl; exact hj
    exact key _ (e.apply_symm_apply j)
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩

theorem isClosedHEP_fatWedge {κ : Type} [Fintype κ] (X : κ → Type u) [∀ j, TopologicalSpace (X j)]
    (b : ∀ j, X j) (hb : ∀ j, IsClosedHEP.{u} ({b j} : Set (X j))) :
    IsClosedHEP.{u} (fatWedge X b) :=
  kify_isClosedHEP (isClosedHEP_fatWedgeO X b hb)

end StableAdams.SimplicialSpaceRealization

namespace StableAdams.SimplicialSpaceRealization

open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest

section SmashT2

variable {κ : Type} [Nonempty κ] (X : κ → Type u) [∀ j, TopologicalSpace (X j)] (b : ∀ j, X j)

/-- The collapse map of the fat wedge. -/
def wedgeConst : C(fatWedge X b, PUnit.{u + 1}) := ⟨fun _ => PUnit.unit, continuous_const⟩

theorem base_mem_fatWedge :
    (WithGeneratedByTopology.equiv.symm b : kify.{u} (∀ j, X j)) ∈ fatWedge X b :=
  ⟨Classical.arbitrary κ, rfl⟩

/-- **The smash is the pushout collapsing the fat wedge.** -/
def smashPushoutHomeo : KSmash X b ≃ₜ Pushout (wedgeConst X b) where
  toFun := Quot.lift (fun p => Pushout.inB (wedgeConst X b) p) fun p q h =>
    (Pushout.inB_eq_inX (f := wedgeConst X b) ⟨p, h.1⟩).trans
      (Pushout.inB_eq_inX (f := wedgeConst X b) ⟨q, h.2⟩).symm
  invFun := Pushout.desc (fun p => smashMk p) (fun _ => smashBase X b) fun a =>
    Quot.sound ⟨a.2, base_mem_fatWedge X b⟩
  left_inv s := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep s
    rfl
  right_inv q := by
    induction q using Pushout.ind with
    | hB p => rfl
    | hX x =>
      change Pushout.inB (wedgeConst X b) (WithGeneratedByTopology.equiv.symm b) = _
      exact Pushout.inB_eq_inX (f := wedgeConst X b) ⟨_, base_mem_fatWedge X b⟩
  continuous_toFun := continuous_quot_lift _ (Pushout.inB _).continuous
  continuous_invFun := Pushout.continuous_of smashMk.continuous continuous_const

instance t2Space_kify {Y : Type*} [TopologicalSpace Y] [T2Space Y] : T2Space (kify.{u} Y) :=
  T2Space.of_injective_continuous WithGeneratedByTopology.equiv.injective
    WithGeneratedByTopology.continuous_equiv

/-- **Hausdorff finite smash**: if every `Xⱼ` is Hausdorff and every basepoint inclusion is closed
HEP, the `k`-product smash is Hausdorff (the fat wedge is closed HEP and the closed-HEP pushout is
Hausdorff; no compactness of the fat wedge is used). -/
theorem t2Space_kSmash [Fintype κ] [∀ j, T2Space (X j)]
    (hb : ∀ j, IsClosedHEP.{u} ({b j} : Set (X j))) : T2Space (KSmash X b) := by
  haveI : T2Space (Pushout (wedgeConst X b)) :=
    Pushout.t2Space_pushout (isClosedHEP_fatWedge X b hb)
  exact (smashPushoutHomeo X b).isEmbedding.t2Space

end SmashT2

section ConeSmashT2

variable {ι : Type} [Nonempty ι] [Fintype ι] {U A : ι → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, TopologicalSpace (A j)] (f : ∀ j, C(U j, A j))

/-- **The smash of mapping cones of maps of Hausdorff spaces is Hausdorff.** -/
theorem t2Space_mSmash [∀ j, T2Space (U j)] [∀ j, T2Space (A j)] : T2Space (MSmash f) := by
  haveI : ∀ j, T2Space (MCone (f j)) := fun j => t2Space_mcone (f j)
  exact t2Space_kSmash _ _ fun j => isClosedHEP_mcBase (f j)

end ConeSmashT2

end StableAdams.SimplicialSpaceRealization
