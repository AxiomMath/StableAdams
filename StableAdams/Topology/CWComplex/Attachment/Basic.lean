module

public import StableAdams.Topology.Homotopy.Cofibration.Pushout
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex

@[expose] public section

/-!
# Attaching a family of relative CW pairs

For a family `(B_i, A_i)` of relative CW pairs (Mathlib's `RelCWComplex (Bs i) (As i)` in
Hausdorff ambient spaces `Z i`) and maps `a_i : A_i → X`, the quotient
`Y = (Σ i, B_i ⊕ X)/(z ∼ a_i z)` is the ordinary pushout `NDR.Pushout` of the disjoint union of
the relative inclusions along the disjoint union of the `a_i`, with its quotient topology.

* universal property of the ordinary pushout, and of the pointed pushout of wedges;
* `X → Y` is a closed embedding with the HEP, its image is a closed HEP subspace;
* `Y` is compactly generated when `X` and all `A_i` are, Hausdorff when `X` is, weak Hausdorff
  when `X` is compactly generated weak Hausdorff;
* well-pointedness of `X` passes to `Y`;
* the disk pair `(D^n, S^{n-1})` is a relative CW pair, for every `n` including `0`, so all
  characteristic disk attachments are covered.

Hypothesis: the ambient spaces `Z i` of the pairs are Hausdorff (Mathlib's
relative CW API, the weak-topology description and the HEP of the base all use it).
-/

open Topology Set Metric unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.CWHEP

/-! ### Transport and coproducts of closed HEP inclusions -/

/-- Closed HEP subspaces transport along homeomorphisms. -/
theorem isClosedHEP_of_homeomorph {P : Type*} {Q : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] (e : P ≃ₜ Q) {S : Set Q} {T : Set P} (hST : e ⁻¹' S = T)
    (h : IsClosedHEP.{w} T) : IsClosedHEP.{w} S := by
  subst hST
  refine ⟨e.isClosed_preimage.1 h.1, ?_⟩
  intro W _ g H hH
  let φ : C((e ⁻¹' S : Set P), S) := ⟨fun p => ⟨e p, p.2⟩, by fun_prop⟩
  obtain ⟨G, hG0, hG⟩ := h.2 W (g.comp e) (H.comp (φ.prodMap (ContinuousMap.id I)))
    fun p => hH (φ p)
  refine ⟨G.comp ((e.symm : C(Q, P)).prodMap (ContinuousMap.id I)), fun q => ?_, fun s t => ?_⟩
  · change G (e.symm q, 0) = g q
    rw [hG0]
    simp
  · have hs : e.symm s.1 ∈ e ⁻¹' S := by
      change e (e.symm s.1) ∈ S
      rw [e.apply_symm_apply]; exact s.2
    change G (e.symm s.1, t) = H (s, t)
    refine (hG ⟨e.symm s.1, hs⟩ t).trans ?_
    change H (φ ⟨e.symm s.1, hs⟩, t) = H (s, t)
    congr 2
    exact Subtype.ext (e.apply_symm_apply _)

/-- **Coproducts of closed HEP inclusions.** If each `S i ⊂ P i` is a closed HEP subspace, so is
`Σ i, S i ⊂ Σ i, P i`. -/
theorem isClosedHEP_sigma {ι : Type*} {P : ι → Type*} [∀ i, TopologicalSpace (P i)]
    {S : ∀ i, Set (P i)} (h : ∀ i, IsClosedHEP.{w} (S i)) :
    IsClosedHEP.{w} {p : Σ i, P i | p.2 ∈ S p.1} := by
  refine ⟨isClosed_sigma_iff.2 fun i => (h i).1, ?_⟩
  intro W _ g H hH
  let j : ∀ i, C(S i, {p : Σ i, P i | p.2 ∈ S p.1}) := fun i =>
    ⟨fun s => ⟨⟨i, s.1⟩, s.2⟩, by fun_prop⟩
  choose G hG0 hG using fun i => (h i).2 W (g.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)
    (H.comp ((j i).prodMap (ContinuousMap.id I))) fun s => hH (j i s)
  have hc : Continuous fun q : (Σ i, P i) × I => G q.1.1 (q.1.2, q.2) := by
    have : (fun q : (Σ i, P i) × I => G q.1.1 (q.1.2, q.2)) =
        (fun r : Σ i, P i × I => G r.1 r.2) ∘ Homeomorph.sigmaProdDistrib := by
      funext ⟨⟨i, b⟩, t⟩; rfl
    rw [this]
    exact (continuous_sigma fun i => (G i).continuous).comp Homeomorph.sigmaProdDistrib.continuous
  refine ⟨⟨_, hc⟩, fun q => ?_, fun s t => ?_⟩
  · obtain ⟨i, b⟩ := q
    exact hG0 i b
  · obtain ⟨⟨i, b⟩, hb⟩ := s
    exact hG i ⟨b, hb⟩ t

/-! ### The attachment space -/

section Defs

variable {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] (Bs As : ∀ i, Set (Z i))

/-- The disjoint union of the bases, as a subset of the disjoint union `Σ i, B_i`. -/
def sigmaBase : Set (Σ i, Bs i) := {p | (p.2 : Z p.1) ∈ As p.1}

variable {Bs As}

/-- The inclusion `A_i → B_i`. -/
def baseIncl (hAB : ∀ i, As i ⊆ Bs i) (i : ι) : C(As i, Bs i) :=
  ⟨fun a => ⟨a.1, hAB i a.2⟩, by fun_prop⟩

/-- The disjoint union of the inclusions `A_i → B_i`, onto its image `sigmaBase`. -/
def sigmaBaseMap (hAB : ∀ i, As i ⊆ Bs i) : (Σ i, As i) → sigmaBase Bs As :=
  fun p => ⟨⟨p.1, baseIncl hAB p.1 p.2⟩, p.2.2⟩

theorem isEmbedding_sigmaBaseMap (hAB : ∀ i, As i ⊆ Bs i) :
    IsEmbedding (sigmaBaseMap hAB) := by
  have h : IsEmbedding (Subtype.val ∘ sigmaBaseMap hAB) := by
    have e : Subtype.val ∘ sigmaBaseMap hAB = @Sigma.map ι ι (fun i => As i) (fun i => Bs i) id
        (fun i => inclusion (hAB i)) := by
      funext ⟨i, z⟩; rfl
    rw [e]
    exact (isEmbedding_sigmaMap Function.injective_id).2
      fun i => IsEmbedding.inclusion (hAB i)
  exact (IsEmbedding.subtypeVal.of_comp_iff).1 h

/-- `Σ i, A_i` is homeomorphic to the subspace `sigmaBase` of `Σ i, B_i`. -/
def sigmaBaseHomeo (hAB : ∀ i, As i ⊆ Bs i) : (Σ i, As i) ≃ₜ sigmaBase Bs As :=
  (isEmbedding_sigmaBaseMap hAB).toHomeomorphOfSurjective fun p =>
    ⟨⟨p.1.1, ⟨p.1.2.1, p.2⟩⟩, rfl⟩

@[simp] theorem sigmaBaseHomeo_apply (hAB : ∀ i, As i ⊆ Bs i) (p : Σ i, As i) :
    sigmaBaseHomeo hAB p = sigmaBaseMap hAB p := rfl

variable {X : Type w} [TopologicalSpace X]

/-- The disjoint union of the attaching maps, on the subspace `sigmaBase`. -/
def sigmaAttach (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X)) : C(sigmaBase Bs As, X) :=
  ⟨fun p => a p.1.1 ⟨p.1.2.1, p.2⟩, by
    have h : Continuous fun q : Σ i, As i => a q.1 q.2 :=
      continuous_sigma fun i => (a i).continuous
    have := h.comp (sigmaBaseHomeo hAB).symm.continuous
    refine this.congr fun p => ?_
    obtain ⟨⟨i, b⟩, hb⟩ := p
    have e : (sigmaBaseHomeo hAB).symm ⟨⟨i, b⟩, hb⟩ = ⟨i, ⟨b.1, hb⟩⟩ :=
      (sigmaBaseHomeo hAB).symm_apply_eq.2 rfl
    rw [Function.comp_apply, e]⟩

theorem sigmaAttach_apply (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X)) (i : ι) (z : As i) :
    sigmaAttach hAB a ⟨⟨i, baseIncl hAB i z⟩, z.2⟩ = a i z := rfl

/-- **The attachment space** `Y = (X ⊔ ⊔_i B_i)/(z ∼ a_i z)`: the ordinary pushout of
`Σ i, A_i ⊂ Σ i, B_i` along the disjoint union of the attaching maps, with the quotient
topology of `(Σ i, B_i) ⊕ X`. -/
abbrev Attach (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X)) : Type (max u v w) :=
  NDR.Pushout (sigmaAttach hAB a)

/-- The map `B_i → Y`. -/
def inCell (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X)) (i : ι) : C(Bs i, Attach hAB a) :=
  (Pushout.inB (sigmaAttach hAB a)).comp
    (ContinuousMap.mk (fun b : Bs i => (⟨i, b⟩ : Σ j, Bs j))
      (@continuous_sigmaMk ι (fun j => Bs j) _ i))

/-- The map `X → Y`. -/
abbrev inBase (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X)) : C(X, Attach hAB a) :=
  Pushout.inX (sigmaAttach hAB a)

end Defs

/-! ### The ordinary pushout -/

section Pushout

variable {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] {Bs As : ∀ i, Set (Z i)}
  {X : Type w} [TopologicalSpace X] (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X))

theorem inCell_eq_inBase (i : ι) (z : As i) :
    inCell hAB a i (baseIncl hAB i z) = inBase hAB a (a i z) :=
  Pushout.inB_eq_inX (f := sigmaAttach hAB a) ⟨⟨i, baseIncl hAB i z⟩, z.2⟩

/-- The identifications made in `Y`: a point of `B_i` is identified with a point of `X` exactly
when it lies in `A_i` and is attached to it. -/
theorem inCell_eq_inBase_iff (i : ι) (b : Bs i) (y : X) :
    inCell hAB a i b = inBase hAB a y ↔ ∃ hb : (b : Z i) ∈ As i, a i ⟨b, hb⟩ = y :=
  Pushout.inB_eq_inX_iff (f := sigmaAttach hAB a) (b := ⟨i, b⟩)

/-- Points of `B_i \ A_i` are identified with nothing else. -/
theorem inCell_injective_off_base {i j : ι} {b : Bs i} (hb : (b : Z i) ∉ As i) {b' : Bs j}
    (h : inCell hAB a i b = inCell hAB a j b') : (⟨i, b⟩ : Σ k, Bs k) = ⟨j, b'⟩ :=
  Pushout.eq_of_inB_eq (f := sigmaAttach hAB a) hb h

/-- `Y` carries the quotient topology of `(Σ i, B_i) ⊕ X`. -/
theorem isQuotientMap_attach :
    IsQuotientMap (Pushout.mk (f := sigmaAttach hAB a)) :=
  Pushout.isQuotientMap_mk

theorem attach_ext {W : Type x} [TopologicalSpace W] {φ ψ : C(Attach hAB a, W)}
    (hX : φ.comp (inBase hAB a) = ψ.comp (inBase hAB a))
    (hB : ∀ i, φ.comp (inCell hAB a i) = ψ.comp (inCell hAB a i)) : φ = ψ := by
  ext p
  induction p using Pushout.ind with
  | hB b =>
    obtain ⟨i, b⟩ := b
    exact DFunLike.congr_fun (hB i) b
  | hX y => exact DFunLike.congr_fun hX y

/-- The map out of `Y` induced by compatible maps on `X` and the `B_i`. -/
def attachDesc {W : Type x} [TopologicalSpace W] (g : C(X, W)) (h : ∀ i, C(Bs i, W))
    (hc : ∀ i (z : As i), h i (baseIncl hAB i z) = g (a i z)) : C(Attach hAB a, W) :=
  ⟨Pushout.desc (fun p => h p.1 p.2) g (fun p => hc p.1.1 ⟨p.1.2.1, p.2⟩),
    Pushout.continuous_of (continuous_sigma fun i => (h i).continuous) g.continuous⟩

end Pushout

/-! ### Wedges and the pointed pushout -/

section IndexedWedge

variable {ι : Type u} {P : ι → Type v} [∀ i, TopologicalSpace (P i)] (p₀ : ∀ i, P i)

/-- The relation identifying every basepoint `p₀ i` with an added point `*`. -/
def WedgeRel : Unit ⊕ (Σ i, P i) → Unit ⊕ (Σ i, P i) → Prop :=
  fun s t => ∃ i, s = .inr ⟨i, p₀ i⟩ ∧ t = .inl ()

/-- The wedge `∨_i P_i`, the quotient of `* ⊔ ⊔_i P_i` identifying every basepoint with `*`
(a point for the empty family). -/
def IndexedWedge : Type (max u v) := Quot (WedgeRel p₀)

instance : TopologicalSpace (IndexedWedge p₀) := inferInstanceAs (TopologicalSpace (Quot (WedgeRel p₀)))

namespace IndexedWedge

variable {p₀}

/-- The basepoint of the wedge. -/
def base : IndexedWedge p₀ := Quot.mk _ (.inl ())

/-- The inclusion of a wedge summand. -/
def incl (i : ι) : C(P i, IndexedWedge p₀) :=
  ⟨fun z => Quot.mk _ (.inr ⟨i, z⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩

theorem incl_base (i : ι) : incl i (p₀ i) = (base : IndexedWedge p₀) := Quot.sound ⟨i, rfl, rfl⟩

theorem ind {Q : IndexedWedge p₀ → Prop} (hb : Q base) (hi : ∀ i z, Q (incl i z)) : ∀ w, Q w := by
  intro w
  induction w using Quot.ind with
  | mk s =>
    cases s with
    | inl _ => exact hb
    | inr q => exact hi q.1 q.2

/-- The map out of the wedge given by based maps on the summands. -/
def lift {W : Type x} [TopologicalSpace W] (F : ∀ i, C(P i, W)) (w : W)
    (hF : ∀ i, F i (p₀ i) = w) : C(IndexedWedge p₀, W) :=
  ⟨Quot.lift (Sum.elim (fun _ => w) fun q => F q.1 q.2) (by rintro _ _ ⟨i, rfl, rfl⟩; exact hF i),
    continuous_quot_lift _ (continuous_sum_dom.2
      ⟨continuous_const, continuous_sigma fun i => (F i).continuous⟩)⟩

@[simp] theorem lift_base {W : Type x} [TopologicalSpace W] (F : ∀ i, C(P i, W)) (w : W)
    (hF : ∀ i, F i (p₀ i) = w) : lift F w hF base = w := rfl

@[simp] theorem lift_incl {W : Type x} [TopologicalSpace W] (F : ∀ i, C(P i, W)) (w : W)
    (hF : ∀ i, F i (p₀ i) = w) (i : ι) (z : P i) : lift F w hF (incl i z) = F i z := rfl

end IndexedWedge

end IndexedWedge

/-! ### Closed HEP, separation and compact generation -/

/-- Hausdorff spaces are weak Hausdorff. -/
theorem isWeakHausdorff_of_t2 {Y : Type u} [TopologicalSpace Y] [T2Space Y] :
    IsWeakHausdorff Y :=
  fun _ f => (isCompact_range f.continuous).isClosed

/-- **Relative CW complexes are compactly generated over a compactly generated base**: a relative
CW complex in a Hausdorff space is a quotient of its base and its closed cells. -/
theorem uCompactlyGeneratedSpace_relCW {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    {C D : Set Z} [RelCWComplex C D] [UCompactlyGeneratedSpace.{x} D] :
    UCompactlyGeneratedSpace.{x} C := by
  have h₁ : UCompactlyGeneratedSpace.{x}
      (Σ c : (Σ m, RelCWComplex.cell C m), closedBall (0 : Fin c.1 → ℝ) 1) := inferInstance
  have : UCompactlyGeneratedSpace.{x} (RelCellSum C) :=
    @instUCompactlyGeneratedSpaceSum _ _ _ _ _ _
  exact uCompactlyGeneratedSpace_of_coinduced continuous_relCellQuot
    isQuotientMap_relCellQuot.eq_coinduced

section CW

variable {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
  {Bs As : ∀ i, Set (Z i)} [∀ i, RelCWComplex (Bs i) (As i)]
  {X : Type w} [TopologicalSpace X] (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X))

variable (Bs As) in
/-- The disjoint union of the bases is a closed HEP subspace of the disjoint union of the
pairs. -/
theorem isClosedHEP_sigmaBase : IsClosedHEP.{x} (sigmaBase Bs As) :=
  isClosedHEP_sigma fun i => isClosedHEP_relCW (C := Bs i) (D := As i)

/-- `X → Y` is a closed embedding. -/
theorem isClosedEmbedding_inBase : IsClosedEmbedding (inBase hAB a) :=
  Pushout.isClosedEmbedding_inX (isClosedHEP_sigmaBase.{u, v, 0} Bs As).1

/-- `X → Y` has the homotopy extension property, for targets in every universe. -/
theorem hasHEP_inBase : HasHEP.{x} (inBase hAB a) :=
  Pushout.hasHEP_inX (isClosedHEP_sigmaBase.{u, v, x} Bs As).2

/-- The image of `X` is a closed HEP subspace of `Y`. -/
theorem isClosedHEP_range_inBase : IsClosedHEP.{x} (range (inBase hAB a)) :=
  (Pushout.pushout_isClosedHEP (f := sigmaAttach hAB a)
    (isClosedHEP_sigmaBase.{u, v, max u v} Bs As)).2.2

/-- **Hausdorff.** `Y` is Hausdorff when `X` is. -/
theorem t2Space_attach [T2Space X] : T2Space (Attach hAB a) :=
  Pushout.t2Space_pushout (isClosedHEP_sigmaBase.{u, v, max u v} Bs As)

/-- **Compactly generated.** `Y` is compactly generated when `X` and all bases `A_i` are. -/
theorem uCompactlyGeneratedSpace_attach [∀ i, UCompactlyGeneratedSpace.{max u v} (As i)]
    [UCompactlyGeneratedSpace.{w} X] : UCompactlyGeneratedSpace.{max u v w} (Attach hAB a) := by
  have : ∀ i, UCompactlyGeneratedSpace.{max u v} (Bs i) := fun i =>
    uCompactlyGeneratedSpace_relCW (C := Bs i) (D := As i)
  exact Pushout.uCompactlyGeneratedSpace_pushout

/-- **Well-pointed.** If `{x₀} ⊂ X` is a closed HEP subspace, so is `{x₀} ⊂ Y`. -/
theorem isClosedHEP_singleton_attach (x₀ : X) (h : IsClosedHEP.{w} ({x₀} : Set X)) :
    IsClosedHEP.{x} ({inBase hAB a x₀} : Set (Attach hAB a)) := by
  have hR := isClosedHEP_range_inBase.{u, v, w, max u v w} hAB a
  let e := (isClosedEmbedding_inBase hAB a).isEmbedding.toHomeomorph
  have hT : IsClosedHEP.{max u v w}
      (Subtype.val ⁻¹' {inBase hAB a x₀} : Set (range (inBase hAB a))) := by
    refine isClosedHEP_of_homeomorph e (T := {x₀}) ?_ (ndr_of_closed_hep h).some.isClosedHEP
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact (Pushout.inX_injective (f := sigmaAttach hAB a)).eq_iff
  exact isClosedHEP_trans (by rintro _ rfl; exact ⟨x₀, rfl⟩) hR hT

end CW

section WeakHausdorff

variable {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
  {Bs As : ∀ i, Set (Z i)} [∀ i, RelCWComplex (Bs i) (As i)]
  {X : Type (max u v)} [TopologicalSpace X] (hAB : ∀ i, As i ⊆ Bs i) (a : ∀ i, C(As i, X))

/-- **Weak Hausdorff.** For compactly generated weak Hausdorff `X` and compactly generated bases,
`Y` is weak Hausdorff. -/
theorem isWeakHausdorff_attach [∀ i, UCompactlyGeneratedSpace.{max u v} (As i)]
    [UCompactlyGeneratedSpace.{max u v} X] (hX : IsWeakHausdorff X) :
    IsWeakHausdorff (Attach hAB a) := by
  have : ∀ i, UCompactlyGeneratedSpace.{max u v} (Bs i) := fun i =>
    uCompactlyGeneratedSpace_relCW (C := Bs i) (D := As i)
  exact Pushout.isWeakHausdorff_pushout isWeakHausdorff_of_t2 hX
    (isClosedHEP_sigmaBase.{u, v, max u v} Bs As)

end WeakHausdorff

/-! ### Characteristic disk attachments -/

section Disk

/-- The characteristic map of the single cell of `(D^n, S^{n-1})`: the identity on the open
ball. -/
def diskMap (n : ℕ) : (m : ℕ) → m = n → PartialEquiv (Fin m → ℝ) (Fin n → ℝ)
  | _, rfl => (PartialEquiv.refl _).restr (ball 0 1)

theorem coe_diskMap (n : ℕ) : ⇑(diskMap n n rfl) = id := by
  simp [diskMap]

theorem coe_diskMap_symm (n : ℕ) : ⇑(diskMap n n rfl).symm = id := by
  simp [diskMap]

/-- **The disk pair.** `(D^n, S^{n-1})` (the closed unit ball and the unit sphere of
`Fin n → ℝ` with the sup norm, Mathlib's model cells) is a relative CW complex with one
`n`-cell, for every `n` including `n = 0`, where `D^0` is a point and `S^{-1} = ∅`. -/
@[instance_reducible]
def diskRelCW (n : ℕ) : RelCWComplex (closedBall (0 : Fin n → ℝ) 1) (sphere 0 1) where
  cell m := PLift (m = n)
  map m i := diskMap n m i.down
  source_eq := by
    rintro m ⟨rfl⟩
    simp [diskMap]
  continuousOn := by
    rintro m ⟨rfl⟩
    rw [coe_diskMap]; exact continuousOn_id
  continuousOn_symm := by
    rintro m ⟨rfl⟩
    rw [coe_diskMap_symm]; exact continuousOn_id
  pairwiseDisjoint' := by
    rintro ⟨m, ⟨rfl⟩⟩ - ⟨m', ⟨h⟩⟩ - hne
    subst h
    exact absurd rfl hne
  disjointBase' := by
    rintro m ⟨rfl⟩
    rw [coe_diskMap, image_id]
    exact sphere_disjoint_ball.symm
  mapsTo := by
    rintro m ⟨rfl⟩
    refine ⟨fun _ => ∅, fun y hy => Or.inl ?_⟩
    rw [coe_diskMap]; exact hy
  closed' := by
    rintro A hA ⟨h, -⟩
    have := h n ⟨rfl⟩
    rwa [show diskMap n n (PLift.up rfl).down = diskMap n n rfl from rfl, coe_diskMap, image_id,
      inter_eq_left.2 hA] at this
  isClosedBase := isClosed_sphere
  union' := by
    ext y
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hy | ⟨m, ⟨rfl⟩, hy⟩)
      · exact sphere_subset_closedBall hy
      · rwa [show diskMap m m (PLift.up rfl).down = diskMap m m rfl from rfl, coe_diskMap,
          image_id] at hy
    · intro hy
      refine Or.inr ⟨n, ⟨rfl⟩, ?_⟩
      rwa [show diskMap n n (PLift.up rfl).down = diskMap n n rfl from rfl, coe_diskMap,
        image_id]

variable {ι : Type u} (n : ι → ℕ) {X : Type w} [TopologicalSpace X]
  (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, X))

/-- **Disk attachments.** `X ∪_{⊔ a_i} ⊔_i D^{n_i}`, the attachment of the family of disk pairs
`(D^{n_i}, S^{n_i - 1})` along `a_i : S^{n_i - 1} → X` (zero-cells when `n_i = 0`). -/
abbrev DiskAttach : Type (max u w) :=
  Attach (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a

/-- **Quotient attachments of relative CW pairs, disk attachments.** For every family of
characteristic disk attachments (any dimensions, including zero-cells): `X → Y` is a closed
embedding with the HEP whose image is a closed HEP subspace; `Y` is Hausdorff if `X` is,
compactly generated if `X` is, and well-pointed if `X` is. -/
theorem diskAttach_props :
    IsClosedEmbedding (inBase (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
      (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a) ∧
    HasHEP.{x} (inBase (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
      (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a) ∧
    IsClosedHEP.{x} (range (inBase (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
      (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a)) ∧
    (T2Space X → T2Space (DiskAttach n a)) ∧
    (UCompactlyGeneratedSpace.{w} X → UCompactlyGeneratedSpace.{max u w} (DiskAttach n a)) ∧
    (∀ x₀ : X, IsClosedHEP.{w} ({x₀} : Set X) →
      IsClosedHEP.{x} ({(inBase (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
        (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a x₀)} :
          Set (DiskAttach n a))) := by
  let _ : ∀ i, RelCWComplex (closedBall (0 : Fin (n i) → ℝ) 1) (sphere 0 1) :=
    fun i => diskRelCW (n i)
  exact ⟨isClosedEmbedding_inBase _ a, hasHEP_inBase _ a, isClosedHEP_range_inBase _ a,
    fun _ => t2Space_attach _ a, fun _ => uCompactlyGeneratedSpace_attach _ a,
    fun x₀ h => isClosedHEP_singleton_attach _ a x₀ h⟩

end Disk

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.CWHEP
