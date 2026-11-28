module

public import StableAdams.Topology.Category.CGWH.WeakHausdorff.CompactImage
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd

@[expose] public section

/-!
# Closed HEP pushouts and the collapse of a contractible subspace

For a closed HEP inclusion `A ⊂ B` and a map `f : A → X`, the ordinary quotient pushout
`B ⊔_A X` contains `X` as a closed embedded subspace with the HEP, and the NDR data of `(B, A)`
descend to NDR data for `(B ⊔_A X, X)`. The pushout is compactly generated, Hausdorff and weak
Hausdorff when `B` and `X` are. Closed HEP inclusions compose. If `A` contracts within itself to
`a₀`, the collapse `B → B/A` is a homotopy equivalence, based when the contraction fixes `a₀`;
the collapse is compactly generated when `B` is, and Hausdorff when `A` is compact in a
Hausdorff `B`.
-/

open unitInterval Topology Set StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.NDR

/-! ### Generic support -/

/-- Continuity on `(α ⊕ β) × γ` is tested on the two summands. -/
theorem continuous_sum_prod {α β γ Z : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace Z] {F : (α ⊕ β) × γ → Z}
    (h₁ : Continuous fun p : α × γ => F (Sum.inl p.1, p.2))
    (h₂ : Continuous fun p : β × γ => F (Sum.inr p.1, p.2)) : Continuous F := by
  have : F = Sum.elim (fun p : α × γ => F (Sum.inl p.1, p.2))
      (fun p : β × γ => F (Sum.inr p.1, p.2)) ∘ Homeomorph.sumProdDistrib := by
    funext ⟨s, c⟩
    cases s <;> simp [Homeomorph.sumProdDistrib_apply]
  rw [this]
  exact (h₁.sumElim h₂).comp (Homeomorph.continuous _)

/-- In a weak Hausdorff space the equalizer of two maps from a compact Hausdorff space is
closed: both maps factor through the compact Hausdorff image of `M ⊕ M`. -/
theorem isClosed_eq_of_isWeakHausdorff {Y : Type u} [TopologicalSpace Y] (hY : IsWeakHausdorff Y)
    {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] (φ₁ φ₂ : C(M, Y)) :
    IsClosed {m | φ₁ m = φ₂ m} := by
  let s : C(M ⊕ M, Y) := ⟨Sum.elim φ₁ φ₂, φ₁.continuous.sumElim φ₂.continuous⟩
  have := hY.t2Space_range s
  let ψ₁ : M → range s := fun m => ⟨φ₁ m, Sum.inl m, rfl⟩
  let ψ₂ : M → range s := fun m => ⟨φ₂ m, Sum.inr m, rfl⟩
  have h₁ : Continuous ψ₁ := φ₁.continuous.subtype_mk _
  have h₂ : Continuous ψ₂ := φ₂.continuous.subtype_mk _
  have : {m | φ₁ m = φ₂ m} = {m | ψ₁ m = ψ₂ m} := by
    ext m; simp only [mem_ofPred_eq, ψ₁, ψ₂, Subtype.ext_iff]
  rw [this]
  exact _root_.isClosed_eq h₁ h₂

/-- **Equalizer criterion.** A compactly generated space in which the equalizer of every pair of
maps from a compact Hausdorff space is closed is weak Hausdorff. -/
theorem isWeakHausdorff_of_isClosed_eq {T : Type u} [TopologicalSpace T]
    [UCompactlyGeneratedSpace.{u} T]
    (h : ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g₁ g₂ : C(K, T)),
      IsClosed {k | g₁ k = g₂ k}) : IsWeakHausdorff T := by
  intro K f
  refine UCompactlyGeneratedSpace.isClosed fun S g => ?_
  have hE := h (S × K) (g.comp (ContinuousMap.fst)) (f.comp ContinuousMap.snd)
  have : g ⁻¹' range f = Prod.fst '' {p : S × K | g p.1 = f p.2} := by
    ext c
    simp only [mem_preimage, mem_range, mem_image, mem_ofPred_eq, Prod.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hE

/-- Local separation through an embedded weak Hausdorff space: if two maps from a compact
Hausdorff space land, near `k₀`, in the image of an embedding of a weak Hausdorff space and
differ at `k₀`, then they differ on a neighbourhood of `k₀`. -/
theorem exists_isOpen_ne_of_embedding {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {T : Type*} [TopologicalSpace T] {Y : Type u} [TopologicalSpace Y]
    (hY : IsWeakHausdorff Y) (e : C(Y, T)) (he : IsEmbedding e) (r₁ r₂ : C(K, T)) {N : Set K}
    (hN : IsOpen N) {k₀ : K} (hk₀ : k₀ ∈ N) (h₁ : ∀ k ∈ N, r₁ k ∈ range e)
    (h₂ : ∀ k ∈ N, r₂ k ∈ range e) (hne : r₁ k₀ ≠ r₂ k₀) :
    ∃ O : Set K, IsOpen O ∧ k₀ ∈ O ∧ ∀ k ∈ O, r₁ k ≠ r₂ k := by
  obtain ⟨M, hM, hMc, hMN⟩ := exists_mem_nhds_isClosed_subset (hN.mem_nhds hk₀)
  have : CompactSpace M := isCompact_iff_compactSpace.1 hMc.isCompact
  let ι : C(M, K) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ₁ := liftOfRange e he (r₁.comp ι) fun m => h₁ m (hMN m.2)
  let φ₂ := liftOfRange e he (r₂.comp ι) fun m => h₂ m (hMN m.2)
  have hE := isClosed_eq_of_isWeakHausdorff hY φ₁ φ₂
  have key : ∀ m : M, φ₁ m = φ₂ m ↔ r₁ m = r₂ m := fun m => by
    rw [← he.injective.eq_iff, liftOfRange_spec, liftOfRange_spec]; rfl
  obtain ⟨O', hO', hO'eq⟩ := isOpen_induced_iff.1 hE.isOpen_compl
  refine ⟨O' ∩ interior M, hO'.inter isOpen_interior, ⟨?_, mem_interior_iff_mem_nhds.2 hM⟩, ?_⟩
  · have : (⟨k₀, mem_of_mem_nhds hM⟩ : M) ∈ Subtype.val ⁻¹' O' := by
      rw [hO'eq]; exact fun h => hne ((key _).1 h)
    exact this
  · intro k hk h
    have hm : (⟨k, interior_subset hk.2⟩ : M) ∈ Subtype.val ⁻¹' O' := hk.1
    rw [hO'eq] at hm
    exact hm ((key _).2 h)

/-- **Composition.** HEP maps compose (for each target universe). -/
theorem HasHEP.comp' {A : Type*} {B : Type*} {C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {j₁ : C(A, B)} {j₂ : C(B, C)}
    (h₁ : HasHEP.{w} j₁) (h₂ : HasHEP.{w} j₂) : HasHEP.{w} (j₂.comp j₁) := by
  intro Z _ g H hH
  obtain ⟨G₁, hG₁0, hG₁⟩ := h₁ Z (g.comp j₂) H hH
  obtain ⟨G, hG0, hG⟩ := h₂ Z g G₁ hG₁0
  exact ⟨G, hG0, fun a t => (hG (j₁ a) t).trans (hG₁ a t)⟩

/-- **Composition of closed HEP subspaces.** If `B ⊂ C` is closed HEP and `A ⊂ B` is closed HEP
in `B`, then `A ⊂ C` is closed HEP, for targets in every universe. -/
theorem isClosedHEP_trans {C : Type u} [TopologicalSpace C] {A B : Set C} (hAB : A ⊆ B)
    (hB : IsClosedHEP.{u} B) (hA : IsClosedHEP.{u} (Subtype.val ⁻¹' A : Set B)) :
    IsClosedHEP.{w} A := by
  have hB' : IsClosedHEP.{w} B := (ndr_of_closed_hep hB).some.isClosedHEP
  have hA' : IsClosedHEP.{w} (Subtype.val ⁻¹' A : Set B) := (ndr_of_closed_hep hA).some.isClosedHEP
  refine ⟨?_, ?_⟩
  · have := hA.1.trans hB.1
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAB] at this
  · intro Z _ g H hH
    let φ : C((Subtype.val ⁻¹' A : Set B), A) := ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
    obtain ⟨G₁, hG₁0, hG₁⟩ := hA'.2 Z (g.comp (incl B))
      (H.comp (φ.prodMap (ContinuousMap.id I))) fun a => hH (φ a)
    obtain ⟨G, hG0, hG⟩ := hB'.2 Z g G₁ hG₁0
    exact ⟨G, hG0, fun a t => (hG ⟨a.1, hAB a.2⟩ t).trans (hG₁ ⟨⟨a.1, hAB a.2⟩, a.2⟩ t)⟩

/-! ### The ordinary pushout -/

section Pushout

variable {B : Type u} {X : Type v} [TopologicalSpace B] [TopologicalSpace X] {A : Set B}

/-- The relation `a ~ f a` on `B ⊕ X`. -/
def PushoutRel (f : C(A, X)) : B ⊕ X → B ⊕ X → Prop :=
  fun p q => ∃ a : A, p = Sum.inl a.1 ∧ q = Sum.inr (f a)

/-- The ordinary pushout `B ⊔_A X` of the inclusion `A ⊂ B` along `f : A → X`, with the
quotient topology of `B ⊕ X`. -/
def Pushout (f : C(A, X)) : Type (max u v) := Quot (PushoutRel f)

instance (f : C(A, X)) : TopologicalSpace (Pushout f) :=
  inferInstanceAs (TopologicalSpace (Quot (PushoutRel f)))

namespace Pushout

variable {f : C(A, X)}

/-- The quotient map `B ⊕ X → B ⊔_A X`. -/
def mk : B ⊕ X → Pushout f := Quot.mk _

theorem isQuotientMap_mk : IsQuotientMap (mk (f := f)) := isQuotientMap_quot_mk

variable (f) in
/-- The map `B → B ⊔_A X`. -/
def inB : C(B, Pushout f) := ⟨fun b => mk (.inl b), isQuotientMap_mk.continuous.comp continuous_inl⟩

variable (f) in
/-- The map `X → B ⊔_A X`. -/
def inX : C(X, Pushout f) := ⟨fun x => mk (.inr x), isQuotientMap_mk.continuous.comp continuous_inr⟩

theorem inB_eq_inX (a : A) : inB f a.1 = inX f (f a) := Quot.sound ⟨a, rfl, rfl⟩

theorem ind {P : Pushout f → Prop} (hB : ∀ b, P (inB f b)) (hX : ∀ x, P (inX f x)) :
    ∀ p, P p := by
  intro p
  induction p using Quot.ind with
  | mk s => cases s with
    | inl b => exact hB b
    | inr x => exact hX x

/-- A function on the pushout from compatible functions on `B` and `X`. -/
def desc {Z : Sort*} (F : B → Z) (G : X → Z) (h : ∀ a : A, F a = G (f a)) : Pushout f → Z :=
  Quot.lift (Sum.elim F G) (by rintro _ _ ⟨a, rfl, rfl⟩; exact h a)

@[simp] theorem desc_inB {Z : Sort*} (F : B → Z) (G : X → Z) (h : ∀ a : A, F a = G (f a)) (b : B) :
    desc F G h (inB f b) = F b := rfl

@[simp] theorem desc_inX {Z : Sort*} (F : B → Z) (G : X → Z) (h : ∀ a : A, F a = G (f a)) (x : X) :
    desc F G h (inX f x) = G x := rfl

open Classical in
/-- The canonical bijection-type classifier `B ⊔_A X → X ⊕ (B \ A)`. -/
def classify : Pushout f → X ⊕ {b : B // b ∉ A} :=
  desc (fun b => if hb : b ∈ A then .inl (f ⟨b, hb⟩) else .inr ⟨b, hb⟩) Sum.inl
    (fun a => by simp only [dite_eq_left a.2])

theorem classify_inX (x : X) : classify (inX f x) = .inl x := rfl

theorem classify_inB_of_mem {b : B} (hb : b ∈ A) : classify (inB f b) = .inl (f ⟨b, hb⟩) := by
  simp [classify, hb]

theorem classify_inB_of_notMem {b : B} (hb : b ∉ A) : classify (inB f b) = .inr ⟨b, hb⟩ := by
  simp [classify, hb]

theorem inX_injective : Function.Injective (inX f) := fun x x' h => by
  have := congrArg classify h
  rwa [classify_inX, classify_inX, Sum.inl.injEq] at this

theorem inB_eq_inX_iff {b : B} {x : X} : inB f b = inX f x ↔ ∃ hb : b ∈ A, f ⟨b, hb⟩ = x := by
  constructor
  · intro h
    have := congrArg classify h
    rw [classify_inX] at this
    by_cases hb : b ∈ A
    · rw [classify_inB_of_mem hb, Sum.inl.injEq] at this; exact ⟨hb, this⟩
    · rw [classify_inB_of_notMem hb] at this; exact absurd this Sum.inr_ne_inl
  · rintro ⟨hb, rfl⟩; exact inB_eq_inX ⟨b, hb⟩

theorem inB_mem_range_inX_iff {b : B} : inB f b ∈ range (inX f) ↔ b ∈ A :=
  ⟨fun ⟨_, hx⟩ => (inB_eq_inX_iff.1 hx.symm).1, fun hb => ⟨_, (inB_eq_inX ⟨b, hb⟩).symm⟩⟩

theorem eq_of_inB_eq {b b' : B} (hb : b ∉ A) (h : inB f b = inB f b') : b = b' := by
  have := congrArg classify h
  rw [classify_inB_of_notMem hb] at this
  by_cases hb' : b' ∈ A
  · rw [classify_inB_of_mem hb'] at this; exact absurd this Sum.inr_ne_inl
  · rw [classify_inB_of_notMem hb', Sum.inr.injEq, Subtype.mk.injEq] at this; exact this

theorem cases (p : Pushout f) : (∃ x, p = inX f x) ∨ ∃ b, b ∉ A ∧ p = inB f b := by
  induction p using ind with
  | hB b =>
    by_cases hb : b ∈ A
    · exact Or.inl ⟨f ⟨b, hb⟩, inB_eq_inX ⟨b, hb⟩⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  | hX x => exact Or.inl ⟨x, rfl⟩

theorem continuous_of {Z : Type*} [TopologicalSpace Z] {F : Pushout f → Z}
    (hB : Continuous fun b => F (inB f b)) (hX : Continuous fun x => F (inX f x)) :
    Continuous F :=
  isQuotientMap_mk.continuous_iff.2 (continuous_sum_dom.2 ⟨hB, hX⟩)

theorem continuous_prod_of {Z : Type*} [TopologicalSpace Z] {F : Pushout f × I → Z}
    (hB : Continuous fun p : B × I => F (inB f p.1, p.2))
    (hX : Continuous fun p : X × I => F (inX f p.1, p.2)) : Continuous F :=
  continuous_of_prodMap_id isQuotientMap_mk F (continuous_sum_prod hB hX)

/-- A subset of the pushout from compatible subsets of `B` and `X`. -/
def mkSet (SB : Set B) (SX : Set X) (h : ∀ a : A, a.1 ∈ SB ↔ f a ∈ SX) : Set (Pushout f) :=
  {p | desc (· ∈ SB) (· ∈ SX) (fun a => propext (h a)) p}

theorem isOpen_mkSet {SB : Set B} {SX : Set X} (h : ∀ a : A, a.1 ∈ SB ↔ f a ∈ SX)
    (hB : IsOpen SB) (hX : IsOpen SX) : IsOpen (mkSet SB SX h) := by
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_sum_iff]
  exact ⟨hB, hX⟩

theorem disjoint_mkSet {SB SB' : Set B} {SX SX' : Set X} (h : ∀ a : A, a.1 ∈ SB ↔ f a ∈ SX)
    (h' : ∀ a : A, a.1 ∈ SB' ↔ f a ∈ SX') (hdB : Disjoint SB SB') (hdX : Disjoint SX SX') :
    Disjoint (mkSet SB SX h) (mkSet SB' SX' h') := by
  refine Set.disjoint_left.2 fun p => ?_
  induction p using ind with
  | hB b => exact fun h₁ h₂ => Set.disjoint_left.1 hdB h₁ h₂
  | hX x => exact fun h₁ h₂ => Set.disjoint_left.1 hdX h₁ h₂

/-- Separation of two points by compatible open sets of `B` and `X`. -/
theorem separated_of_mkSet {p q : Pushout f} (SB SB' : Set B) (SX SX' : Set X)
    (h : ∀ a : A, a.1 ∈ SB ↔ f a ∈ SX) (h' : ∀ a : A, a.1 ∈ SB' ↔ f a ∈ SX')
    (hoB : IsOpen SB) (hoX : IsOpen SX) (hoB' : IsOpen SB') (hoX' : IsOpen SX')
    (hdB : Disjoint SB SB') (hdX : Disjoint SX SX') (hp : p ∈ mkSet SB SX h)
    (hq : q ∈ mkSet SB' SX' h') :
    ∃ U V : Set (Pushout f), IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V :=
  ⟨_, _, isOpen_mkSet h hoB hoX, isOpen_mkSet h' hoB' hoX', hp, hq, disjoint_mkSet h h' hdB hdX⟩

/-! #### `X` is a closed embedded subspace with the HEP -/

theorem isClosedEmbedding_inX (hA : IsClosed A) : IsClosedEmbedding (inX f) := by
  refine .of_continuous_injective_isClosedMap (inX f).continuous inX_injective fun C hC => ?_
  rw [← isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
  refine ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' (mk ⁻¹' (inX f '' C)) = Subtype.val '' (f ⁻¹' C) := by
      ext b
      change inB f b ∈ inX f '' C ↔ _
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨x, hx, hxb⟩
        obtain ⟨hb, rfl⟩ := inB_eq_inX_iff.1 hxb.symm
        exact ⟨hb, hx⟩
      · rintro ⟨hb, hx⟩
        exact ⟨_, hx, (inB_eq_inX ⟨b, hb⟩).symm⟩
    rw [this]
    exact hA.isClosedMap_subtype_val _ (hC.preimage f.continuous)
  · have : Sum.inr ⁻¹' (mk ⁻¹' (inX f '' C)) = C := by
      ext x
      exact inX_injective.mem_set_image
    rw [this]; exact hC

/-- **HEP descends to the pushout.** Extend on `B` the homotopy prescribed on `A` through `X`. -/
theorem hasHEP_inX (hA : HasHEP.{w} (incl A)) : HasHEP.{w} (inX f) := by
  intro Z _ g H hH
  obtain ⟨G, hG0, hGA⟩ := hA Z (g.comp (inB f))
    (H.comp ((f : C(A, X)).prodMap (ContinuousMap.id I))) fun a => by
      change H (f a, 0) = g (inB f a.1)
      rw [hH, inB_eq_inX]
  refine ⟨⟨fun q => desc (fun b => G (b, q.2)) (fun x => H (x, q.2)) (fun a => hGA a q.2) q.1,
    continuous_prod_of G.continuous H.continuous⟩, fun p => ?_, fun x t => rfl⟩
  induction p using ind with
  | hB b => exact hG0 b
  | hX x => exact hH x

variable (f) in
/-- **The descended NDR data** for `X ⊂ B ⊔_A X`: `u` and `h` of `(B, A)` on `B`, and `0` and the
stationary deformation on `X`. -/
def descNDR (D : NDRPair A) : NDRPair (range (inX f)) where
  u := ⟨desc D.u (fun _ => 0) fun a => (D.u_eq_zero_iff a.1).2 a.2,
    continuous_of D.u.continuous continuous_const⟩
  h := ⟨fun q => desc (fun b => inB f (D.h (b, q.2))) (inX f)
      (fun a => by rw [D.h_fix _ a.2]; exact inB_eq_inX a) q.1,
    continuous_prod_of ((inB f).continuous.comp D.h.continuous) (inX f).continuous.fst'⟩
  preimage_zero := by
    ext p
    induction p using ind with
    | hB b =>
      change D.u b = 0 ↔ _
      rw [D.u_eq_zero_iff, inB_mem_range_inX_iff]
    | hX x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  h_zero p := by
    induction p using ind with
    | hB b => exact congrArg (inB f) (D.h_zero b)
    | hX x => rfl
  h_fix p hp t := by
    obtain ⟨x, rfl⟩ := hp
    rfl
  h_mem p t h1 ht := by
    induction p using ind with
    | hB b =>
      exact inB_mem_range_inX_iff.2 (D.h_mem b t h1 ht)
    | hX x => exact ⟨x, rfl⟩

theorem descNDR_u_inB (D : NDRPair A) (b : B) : (descNDR f D).u (inB f b) = D.u b := rfl

theorem descNDR_h_inB (D : NDRPair A) (b : B) (t : I) :
    (descNDR f D).h (inB f b, t) = inB f (D.h (b, t)) := rfl

/-- **Pushout of a closed HEP inclusion.** `X → B ⊔_A X` is a closed embedding with the HEP,
and its image is a closed HEP subspace, for targets in every universe. -/
theorem pushout_isClosedHEP (hA : IsClosedHEP.{u} A) :
    IsClosedEmbedding (inX f) ∧ HasHEP.{w} (inX f) ∧ IsClosedHEP.{w} (range (inX f)) :=
  ⟨isClosedEmbedding_inX hA.1,
    hasHEP_inX (((ndr_of_closed_hep hA).some.isClosedHEP : IsClosedHEP.{w} A)).2,
    (descNDR f (ndr_of_closed_hep hA).some).isClosedHEP⟩

/-! #### Compact generation and separation -/

/-- The pushout of compactly generated spaces is compactly generated. -/
theorem uCompactlyGeneratedSpace_pushout [UCompactlyGeneratedSpace.{u} B]
    [UCompactlyGeneratedSpace.{v} X] : UCompactlyGeneratedSpace.{max u v} (Pushout f) :=
  uCompactlyGeneratedSpace_of_coinduced (X := B ⊕ X) isQuotientMap_mk.continuous rfl

/-- The halo retraction `{u < 1} → A`, `b ↦ h(b, 1)`. -/
def haloRetract (D : NDRPair A) : C({b : B // D.u b < 1}, A) :=
  ⟨fun b => ⟨D.h (b.1, 1), D.h_mem b.1 1 b.2 (le_one _)⟩,
    (D.h.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

/-- The halo of `U ⊂ X` in `B`: points of `{u < 1}` retracting into `f⁻¹ U`. -/
def haloSet (D : NDRPair A) (U : Set X) : Set B :=
  Subtype.val '' (haloRetract D ⁻¹' (f ⁻¹' U))

theorem isOpen_haloSet (D : NDRPair A) {U : Set X} (hU : IsOpen U) : IsOpen (haloSet (f := f) D U) :=
  (isOpen_lt D.u.continuous continuous_const).isOpenMap_subtype_val _
    ((hU.preimage f.continuous).preimage (haloRetract D).continuous)

theorem mem_haloSet_iff (D : NDRPair A) (U : Set X) (a : A) :
    a.1 ∈ haloSet (f := f) D U ↔ f a ∈ U := by
  have hu : D.u a.1 < 1 := by rw [(D.u_eq_zero_iff _).2 a.2]; exact zero_lt_one
  have hr : ∀ v : {b : B // D.u b < 1}, v.1 = a.1 → haloRetract D v = a := fun v hv =>
    Subtype.ext (by change D.h (v.1, 1) = a.1; rw [hv, D.h_fix _ a.2])
  constructor
  · rintro ⟨v, hv, hva⟩
    rw [← hr v hva]; exact hv
  · intro h
    exact ⟨⟨a.1, hu⟩, by rw [mem_preimage, mem_preimage, hr _ rfl]; exact h, rfl⟩

theorem disjoint_haloSet (D : NDRPair A) {U U' : Set X} (h : Disjoint U U') :
    Disjoint (haloSet (f := f) D U) (haloSet (f := f) D U') :=
  (Set.disjoint_image_iff Subtype.val_injective).2
    ((h.preimage f).preimage (haloRetract D))

/-- **Hausdorff pushout.** If `B` and `X` are Hausdorff and `A ⊂ B` is closed HEP, then
`B ⊔_A X` is Hausdorff. -/
theorem t2Space_pushout [T2Space B] [T2Space X] (hA : IsClosedHEP.{u} A) :
    T2Space (Pushout f) := by
  obtain ⟨D⟩ := ndr_of_closed_hep hA
  have hpos : ∀ b, b ∉ A → (0 : ℝ) < D.u b := fun b hb =>
    lt_of_le_of_ne (D.u b).2.1 fun h => hb ((D.u_eq_zero_iff b).1 (Subtype.ext h.symm))
  -- an old point and a new point
  have oldNew : ∀ x b, b ∉ A → ∃ U V : Set (Pushout f), IsOpen U ∧ IsOpen V ∧ inX f x ∈ U ∧
      inB f b ∈ V ∧ Disjoint U V := by
    intro x b hb
    have hc := hpos b hb
    refine separated_of_mkSet {b' | (D.u b' : ℝ) < D.u b / 2} {b' | (D.u b / 2 : ℝ) < D.u b'}
      univ ∅ (fun a => ?_) (fun a => ?_) (isOpen_lt (by fun_prop) continuous_const) isOpen_univ
      (isOpen_lt continuous_const (by fun_prop)) isOpen_empty ?_ (disjoint_empty _) trivial ?_
    · simp only [mem_ofPred_eq, (D.u_eq_zero_iff _).2 a.2, Icc.coe_zero, mem_univ, iff_true]
      linarith
    · simp only [mem_ofPred_eq, (D.u_eq_zero_iff _).2 a.2, Icc.coe_zero, mem_empty_iff_false,
        iff_false, not_lt]
      linarith
    · exact Set.disjoint_left.2 fun b' h₁ h₂ => by
        simp only [mem_ofPred_eq] at h₁ h₂; linarith
    · change (D.u b / 2 : ℝ) < D.u b
      linarith
  refine ⟨fun p q hpq => ?_⟩
  rcases cases p with ⟨x, rfl⟩ | ⟨b, hb, rfl⟩ <;> rcases cases q with ⟨x', rfl⟩ | ⟨b', hb', rfl⟩
  · obtain ⟨U, U', hU, hU', hxU, hxU', hUU'⟩ := t2_separation fun h => hpq (congrArg (inX f) h)
    exact separated_of_mkSet _ _ U U' (mem_haloSet_iff D U) (mem_haloSet_iff D U')
      (isOpen_haloSet D hU) hU (isOpen_haloSet D hU') hU' (disjoint_haloSet D hUU') hUU' hxU hxU'
  · exact oldNew x b' hb'
  · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := oldNew x' b hb
    exact ⟨V, U, hV, hU, h2, h1, h3.symm⟩
  · obtain ⟨U, U', hU, hU', hbU, hbU', hUU'⟩ :=
      t2_separation fun h => hpq (congrArg (inB f) h)
    refine separated_of_mkSet (U ∩ Aᶜ) (U' ∩ Aᶜ) ∅ ∅ (fun a => ?_) (fun a => ?_)
      (hU.inter hA.1.isOpen_compl) isOpen_empty (hU'.inter hA.1.isOpen_compl) isOpen_empty
      (hUU'.mono inter_subset_left inter_subset_left) (disjoint_empty _) ⟨hbU, hb⟩ ⟨hbU', hb'⟩
    · exact ⟨fun h => absurd a.2 h.2, fun h => h.elim⟩
    · exact ⟨fun h => absurd a.2 h.2, fun h => h.elim⟩

/-- The open embedding `B \ A → B ⊔_A X`. -/
def inBc : C((Aᶜ : Set B), Pushout f) := (inB f).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem isOpenEmbedding_inBc (hA : IsClosed A) : IsOpenEmbedding (inBc (f := f)) := by
  refine .of_continuous_injective_isOpenMap (inBc (f := f)).continuous
    (fun b b' h => Subtype.ext (eq_of_inB_eq b.2 h)) fun S hS => ?_
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_sum_iff]
  refine ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' (mk ⁻¹' (inBc (f := f) '' S)) = Subtype.val '' S := by
      ext b
      change inB f b ∈ inBc '' S ↔ _
      constructor
      · rintro ⟨s, hs, hsb⟩
        exact ⟨s, hs, eq_of_inB_eq s.2 hsb⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, rfl⟩
    rw [this]
    exact hA.isOpen_compl.isOpenMap_subtype_val _ hS
  · have : Sum.inr ⁻¹' (mk ⁻¹' (inBc (f := f) '' S)) = ∅ := by
      ext x
      change inX f x ∈ inBc '' S ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨s, -, hsx⟩
      exact s.2 (inB_eq_inX_iff.1 hsx).1
    rw [this]; exact isOpen_empty

/-- **Equalizers in the pushout are closed** for maps from compact Hausdorff spaces, when `B`
and `X` are weak Hausdorff. -/
theorem pushout_isClosed_eq {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] {A : Set B}
    {f : C(A, X)} (hB : IsWeakHausdorff B) (hX : IsWeakHausdorff X) (D : NDRPair A)
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g₁ g₂ : C(K, Pushout f)) :
    IsClosed {k | g₁ k = g₂ k} := by
  set DP := descNDR f D
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro k₀ hk₀
  have hk₀' : g₁ k₀ ≠ g₂ k₀ := hk₀
  suffices ∃ O : Set K, IsOpen O ∧ k₀ ∈ O ∧ ∀ k ∈ O, g₁ k ≠ g₂ k by
    obtain ⟨O, hO, hkO, hne⟩ := this
    exact ⟨O, fun k hk => hne k hk, hO, hkO⟩
  have hu₁ : Continuous fun k => DP.u (g₁ k) := DP.u.continuous.comp g₁.continuous
  have hu₂ : Continuous fun k => DP.u (g₂ k) := DP.u.continuous.comp g₂.continuous
  by_cases hu : DP.u (g₁ k₀) = DP.u (g₂ k₀)
  swap
  · exact ⟨{k | DP.u (g₁ k) ≠ DP.u (g₂ k)}, isOpen_ne_fun hu₁ hu₂, hu,
      fun k hk h => hk (congrArg DP.u h)⟩
  by_cases h0 : DP.u (g₁ k₀) = 0
  · -- both points are old: compare their halo retractions in `X`
    have hm₁ : g₁ k₀ ∈ range (inX f) := (DP.u_eq_zero_iff _).1 h0
    have hm₂ : g₂ k₀ ∈ range (inX f) := (DP.u_eq_zero_iff _).1 (hu ▸ h0)
    let Φ : C(Pushout f, Pushout f) :=
      DP.h.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
    have hΦ : ∀ p, Φ p = DP.h (p, 1) := fun _ => rfl
    let N := {k | DP.u (g₁ k) < 1} ∩ {k | DP.u (g₂ k) < 1}
    have hN : IsOpen N :=
      (isOpen_lt hu₁ continuous_const).inter (isOpen_lt hu₂ continuous_const)
    have hk₀N : k₀ ∈ N := by
      refine ⟨?_, ?_⟩ <;> simp only [mem_ofPred_eq]
      · rw [h0]; exact zero_lt_one
      · rw [← hu, h0]; exact zero_lt_one
    obtain ⟨O, hO, hkO, hne⟩ := exists_isOpen_ne_of_embedding hX (inX f)
      (isClosedEmbedding_inX D.isClosed).isEmbedding (Φ.comp g₁) (Φ.comp g₂) hN hk₀N
      (fun k hk => DP.h_mem _ 1 hk.1 (le_one _)) (fun k hk => DP.h_mem _ 1 hk.2 (le_one _))
      (by
        change Φ (g₁ k₀) ≠ Φ (g₂ k₀)
        rwa [hΦ, hΦ, DP.h_fix _ hm₁, DP.h_fix _ hm₂])
    exact ⟨O, hO, hkO, fun k hk h => hne k hk (by simp only [ContinuousMap.comp_apply, h])⟩
  · -- both points lie in the open copy of `B \ A`
    have hW : ∀ p, DP.u p ≠ 0 → p ∈ range (inBc (f := f)) := by
      intro p hp
      rcases cases p with ⟨x, rfl⟩ | ⟨b, hb, rfl⟩
      · exact absurd rfl hp
      · exact ⟨⟨b, hb⟩, rfl⟩
    let N := {k | DP.u (g₁ k) ≠ 0} ∩ {k | DP.u (g₂ k) ≠ 0}
    have hN : IsOpen N :=
      (isOpen_ne_fun hu₁ continuous_const).inter (isOpen_ne_fun hu₂ continuous_const)
    have hk₀N : k₀ ∈ N := ⟨h0, show DP.u (g₂ k₀) ≠ 0 by rw [← hu]; exact h0⟩
    exact exists_isOpen_ne_of_embedding (hB.subtype (· ∈ Aᶜ)) inBc
      (isOpenEmbedding_inBc D.isClosed).isEmbedding g₁ g₂ hN hk₀N
      (fun k hk => hW _ hk.1) (fun k hk => hW _ hk.2) hk₀'

/-- **Weak Hausdorff pushout.** For compactly generated weak Hausdorff `B`, `X` and a closed HEP
inclusion `A ⊂ B`, the pushout `B ⊔_A X` is weak Hausdorff. -/
theorem isWeakHausdorff_pushout {B X : Type u} [TopologicalSpace B] [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} B] [UCompactlyGeneratedSpace.{u} X] {A : Set B}
    {f : C(A, X)} (hB : IsWeakHausdorff B) (hX : IsWeakHausdorff X) (hA : IsClosedHEP.{u} A) :
    IsWeakHausdorff (Pushout f) := by
  have := uCompactlyGeneratedSpace_pushout (f := f)
  exact isWeakHausdorff_of_isClosed_eq fun K _ _ _ g₁ g₂ =>
    pushout_isClosed_eq hB hX (ndr_of_closed_hep hA).some K g₁ g₂

end Pushout

end Pushout

/-! ### The collapse `B → B/A` -/

section Collapse

variable {B : Type u} [TopologicalSpace B]

/-- The relation identifying all points of `A`. -/
def CollapseRel (A : Set B) : B → B → Prop := fun b b' => b ∈ A ∧ b' ∈ A

/-- The collapse `B/A`, with the quotient topology. -/
def Collapse (A : Set B) : Type u := Quot (CollapseRel A)

instance (A : Set B) : TopologicalSpace (Collapse A) :=
  inferInstanceAs (TopologicalSpace (Quot (CollapseRel A)))

/-- The collapse map `q : B → B/A`. -/
def collapse (A : Set B) : C(B, Collapse A) := ⟨Quot.mk _, continuous_quot_mk⟩

theorem isQuotientMap_collapse (A : Set B) : IsQuotientMap (collapse A) := isQuotientMap_quot_mk

theorem collapse_eq {A : Set B} {b b' : B} (hb : b ∈ A) (hb' : b' ∈ A) :
    collapse A b = collapse A b' := Quot.sound ⟨hb, hb'⟩

/-- **Compact collapse is Hausdorff.** Collapsing a compact subspace of a Hausdorff space gives
a Hausdorff space (e.g. a compact arc). -/
theorem t2Space_collapse [T2Space B] {A : Set B} (hA : IsCompact A) : T2Space (Collapse A) := by
  let sat : ∀ S : Set B, (∀ a ∈ A, ∀ a' ∈ A, a ∈ S → a' ∈ S) → Set (Collapse A) :=
    fun S hS => {p | Quot.lift (· ∈ S) (fun a a' h => propext ⟨hS a h.1 a' h.2,
      hS a' h.2 a h.1⟩) p}
  have hsat : ∀ S hS, IsOpen S → IsOpen (sat S hS) := fun S hS hSo =>
    (isQuotientMap_collapse A).isOpen_preimage.1 hSo
  have hdisj : ∀ S S' hS hS', Disjoint S S' → Disjoint (sat S hS) (sat S' hS') :=
    fun S S' hS hS' h => Set.disjoint_left.2 fun p => by
      induction p using Quot.ind with
      | mk b => exact fun h₁ h₂ => Set.disjoint_left.1 h h₁ h₂
  -- a point outside `A` and the collapsed point
  have inOut : ∀ a ∈ A, ∀ b ∉ A, ∃ U V : Set (Collapse A), IsOpen U ∧ IsOpen V ∧
      collapse A a ∈ U ∧ collapse A b ∈ V ∧ Disjoint U V := by
    intro a ha b hb
    obtain ⟨U, V, hU, hV, hAU, hbV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact hA isCompact_singleton
        (disjoint_singleton_right.2 hb)
    have hVA : ∀ a ∈ A, a ∉ V := fun a ha h => Set.disjoint_left.1 hUV (hAU ha) h
    exact ⟨_, _, hsat U (fun a _ a' ha' _ => hAU ha') hU,
      hsat V (fun a ha _ _ h => absurd h (hVA a ha)) hV, hAU ha, hbV rfl,
      hdisj U V (fun a _ a' ha' _ => hAU ha') (fun a ha _ _ h => absurd h (hVA a ha)) hUV⟩
  refine ⟨fun p q hpq => ?_⟩
  induction p using Quot.ind with
  | mk b =>
  induction q using Quot.ind with
  | mk b' =>
  by_cases hb : b ∈ A <;> by_cases hb' : b' ∈ A
  · exact absurd (collapse_eq hb hb') hpq
  · exact inOut b hb b' hb'
  · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := inOut b' hb' b hb
    exact ⟨V, U, hV, hU, h2, h1, h3.symm⟩
  · have hne : b ≠ b' := fun h => hpq (congrArg (collapse A) h)
    obtain ⟨U, U', hU, hU', hbU, hbU', hUU'⟩ := t2_separation hne
    have hAo := hA.isClosed.isOpen_compl
    refine ⟨_, _, hsat (U ∩ Aᶜ) (fun a ha _ _ h => absurd ha h.2) (hU.inter hAo),
      hsat (U' ∩ Aᶜ) (fun a ha _ _ h => absurd ha h.2) (hU'.inter hAo), ⟨hbU, hb⟩, ⟨hbU', hb'⟩,
      hdisj (U ∩ Aᶜ) (U' ∩ Aᶜ) (fun a ha _ _ h => absurd ha h.2) (fun a ha _ _ h => absurd ha h.2)
        (hUU'.mono inter_subset_left inter_subset_left)⟩

variable {A : Set B} {a₀ : A}

/-- The HEP extension `H : B × I → B` of the contraction of `A`, starting at the identity. -/
theorem exists_collapse_extension (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) :
    ∃ G : C(B × I, B), (∀ b, G (b, 0) = b) ∧ ∀ (a : A) t, G (a.1, t) = (K (t, a) : B) :=
  hA.2 B (ContinuousMap.id B)
    ⟨fun p => (K (p.2, p.1) : B),
      continuous_subtype_val.comp (K.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
    fun a => by
      change (K (0, a) : B) = a.1
      rw [K.apply_zero]; rfl

/-- The chosen extension of the contraction. -/
def collapseExt (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) : C(B × I, B) :=
  (exists_collapse_extension hA K).choose

theorem collapseExt_zero (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) (b : B) :
    collapseExt hA K (b, 0) = b :=
  (exists_collapse_extension hA K).choose_spec.1 b

theorem collapseExt_mem (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) (a : A) (t : I) :
    collapseExt hA K (a.1, t) = (K (t, a) : B) :=
  (exists_collapse_extension hA K).choose_spec.2 a t

/-- The homotopy inverse `r : B/A → B`, induced by `H₁`. -/
def collapseInv (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) :
    C(Collapse A, B) :=
  ⟨Quot.lift (fun b => collapseExt hA K (b, 1)) fun b b' h => by
      change collapseExt hA K ((⟨b, h.1⟩ : A).1, 1) = collapseExt hA K ((⟨b', h.2⟩ : A).1, 1)
      rw [collapseExt_mem, collapseExt_mem, K.apply_one, K.apply_one]; rfl,
    continuous_quot_lift _ ((collapseExt hA K).continuous.comp
      (continuous_id.prodMk continuous_const))⟩

theorem collapseInv_collapse (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) (b : B) :
    collapseInv hA K (collapse A b) = collapseExt hA K (b, 1) := rfl

/-- The homotopy `r q ≃ 1_B`, namely `H` run backwards. -/
def collapseLeftHomotopy (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) :
    ContinuousMap.Homotopy ((collapseInv hA K).comp (collapse A)) (ContinuousMap.id B) where
  toFun p := collapseExt hA K (p.2, σ p.1)
  continuous_toFun := by fun_prop
  map_zero_left b := by simp [collapseInv_collapse]
  map_one_left b := by simp [collapseExt_zero]

/-- The homotopy `q r ≃ 1_{B/A}`, descended from `q H` run backwards. -/
def collapseRightHomotopy (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) :
    ContinuousMap.Homotopy ((collapse A).comp (collapseInv hA K)) (ContinuousMap.id (Collapse A))
    where
  toFun p := Quot.lift (fun b => collapse A (collapseExt hA K (b, σ p.1))) (fun b b' h => by
      change collapse A (collapseExt hA K ((⟨b, h.1⟩ : A).1, σ p.1)) =
        collapse A (collapseExt hA K ((⟨b', h.2⟩ : A).1, σ p.1))
      rw [collapseExt_mem, collapseExt_mem]
      exact collapse_eq (K _).2 (K _).2) p.2
  continuous_toFun :=
    (isQuotientMap_collapse A).continuous_lift_prod_right
      ((collapse A).continuous.comp ((collapseExt hA K).continuous.comp
        (continuous_snd.prodMk (continuous_symm.comp continuous_fst))))
  map_zero_left p := by
    induction p using Quot.ind with
    | mk b => simp; rfl
  map_one_left p := by
    induction p using Quot.ind with
    | mk b => simp [collapseExt_zero]; rfl

/-- **The collapse is a homotopy equivalence.** For a closed HEP `A ⊂ B` contracting within
itself to `a₀`, the collapse `q : B → B/A` is a homotopy equivalence with inverse `r`
induced by the extended contraction. -/
def collapseHomotopyEquiv (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) :
    ContinuousMap.HomotopyEquiv B (Collapse A) where
  toFun := collapse A
  invFun := collapseInv hA K
  left_inv := ⟨collapseLeftHomotopy hA K⟩
  right_inv := ⟨collapseRightHomotopy hA K⟩

theorem collapseHomotopyEquiv_toFun (hA : IsClosedHEP.{u} A)
    (K : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a₀)) :
    (collapseHomotopyEquiv hA K).toFun = collapse A := rfl

end Collapse

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.NDR
