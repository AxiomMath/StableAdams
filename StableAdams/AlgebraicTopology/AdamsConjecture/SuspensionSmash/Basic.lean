module

public import Mathlib.Topology.UnitInterval
public import Aesop.BuiltinRules
public import StableAdams.Topology.Category.CGWH.WeakHausdorff.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Pointed suspension smash models

For a topological group `G`, `Susp G` is the unreduced suspension
`(G × [0,1]) / (G × {0} ↦ v₋, G × {1} ↦ v₊)` with the quotient topology and basepoint `v₋`.
`G` acts by left translation on the `G`-coordinate; the action fixes the basepoint
(`smul_vMinus`) and is jointly continuous when `G` is locally compact
(`continuousSMul_susp`, by the quotient-product test `IsQuotientMap.continuous_lift_prod_right`).
For Hausdorff `G` the suspension is Hausdorff, for locally compact Hausdorff `G` it is
compactly generated.

For a pointed space `(Y, y₀)` and `n`, `Smash Y y₀ n` is the quotient of the CGWH product
`KPi Y n` (the k-ification of the product topology on `Fin n → Y`, as in the
`StableAdams.SectionedFibrationClassification.CGWH` finite limits) collapsing the fat wedge `{x | ∃ i, x i = y₀}` to the
basepoint. It is always compactly generated; when `Y` is compact Hausdorff it is compact
Hausdorff. The coordinate action `coordMulAction` of `H^n` (for an action of `H` on `Y` fixing
`y₀`) and the coordinate permutation action `permMulAction` of `Σ_n = Equiv.Perm (Fin n)` are
defined.

`X G n` is `Smash (Susp G) v₋ n` for `n > 0` and the one-point space for `n = 0` (defined
separately; it is not the empty smash `S⁰`).

Scope: weak Hausdorffness of the `n`-fold smash for a noncompact locally compact `G` (where
`Susp G` is not locally compact) is not proved here.
-/

open Topology TopologicalSpace Set unitInterval StableAdams.SectionedFibrationClassification

set_option linter.unusedSectionVars false

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SuspensionSmash

/-! ### Hausdorff quotients from saturated separations -/

section QuotientT2

variable {Z : Type*} [TopologicalSpace Z] (S : Setoid Z)

/-- A set is saturated for `S`. -/
def Saturated (U : Set Z) : Prop := ∀ a b, S.r a b → a ∈ U → b ∈ U

lemma isOpen_image_mk_of_saturated {U : Set Z} (hU : IsOpen U) (hs : Saturated S U) :
    IsOpen ((Quotient.mk S) '' U) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  convert hU using 1
  ext a
  constructor
  · rintro ⟨b, hb, e⟩
    exact hs b a (Quotient.exact e) hb
  · intro ha; exact ⟨a, ha, rfl⟩

/-- A quotient is Hausdorff if inequivalent points have disjoint saturated open
neighbourhoods. -/
lemma t2Space_quotient_of_saturated
    (h : ∀ x z, ¬ S.r x z → ∃ U V : Set Z, IsOpen U ∧ IsOpen V ∧ Saturated S U ∧
      Saturated S V ∧ x ∈ U ∧ z ∈ V ∧ Disjoint U V) :
    T2Space (Quotient S) := by
  refine ⟨fun a b hab => ?_⟩
  induction a using Quotient.inductionOn with | _ x => ?_
  induction b using Quotient.inductionOn with | _ z => ?_
  have hxz : ¬ S.r x z := fun e => hab (Quotient.sound e)
  obtain ⟨U, V, hU, hV, sU, sV, hx, hz, hUV⟩ := h x z hxz
  refine ⟨_, _, isOpen_image_mk_of_saturated S hU sU, isOpen_image_mk_of_saturated S hV sV,
    ⟨x, hx, rfl⟩, ⟨z, hz, rfl⟩, Set.disjoint_left.2 ?_⟩
  rintro q ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  exact Set.disjoint_left.1 hUV ha (sV b a (Quotient.exact e) hb)

end QuotientT2

/-- A Hausdorff space is weak Hausdorff. -/
lemma isWeakHausdorff_of_t2Space {X : Type u} [TopologicalSpace X] [T2Space X] :
    IsWeakHausdorff X :=
  fun _ f => (isCompact_range f.continuous).isClosed

/-! ### The unreduced suspension -/

section Suspension

variable (G : Type u) [TopologicalSpace G]

lemma unitInterval_zero_ne_one : (0 : I) ≠ 1 := by
  intro h
  have := congrArg Subtype.val h
  norm_num at this

/-- The suspension relation on `G × [0,1]`: collapse `G × {0}` and `G × {1}` separately. -/
def suspRel (x y : G × I) : Prop := x = y ∨ (x.2 = 0 ∧ y.2 = 0) ∨ (x.2 = 1 ∧ y.2 = 1)

lemma suspRel.snd_eq {G : Type u} {x y : G × I} (h : suspRel G x y) : x.2 = y.2 := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rfl
  · rw [h1, h2]
  · rw [h1, h2]

/-- The suspension setoid. -/
def suspSetoid : Setoid (G × I) where
  r := suspRel G
  iseqv := by
    refine ⟨fun x => Or.inl rfl, fun {x y} h => ?_, fun {x y z} h₁ h₂ => ?_⟩
    · rcases h with h | h | h
      exacts [Or.inl h.symm, Or.inr (Or.inl ⟨h.2, h.1⟩), Or.inr (Or.inr ⟨h.2, h.1⟩)]
    · rcases h₁ with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h1, h4⟩)
        · exact absurd (h2.symm.trans h3) (unitInterval_zero_ne_one)
      · rcases h₂ with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact absurd (h3.symm.trans h2) (unitInterval_zero_ne_one)
        · exact Or.inr (Or.inr ⟨h1, h4⟩)

/-- **The unreduced suspension** `S_G = (G × [0,1]) / (G × {0} ↦ v₋, G × {1} ↦ v₊)`, with the
quotient topology. -/
def Susp : Type u := Quotient (suspSetoid G)

instance : TopologicalSpace (Susp G) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The quotient map `G × [0,1] ⟶ S_G`. -/
def Susp.mk : G × I → Susp G := Quotient.mk _

lemma Susp.isQuotientMap_mk : IsQuotientMap (Susp.mk G) := isQuotientMap_quotient_mk'

@[continuity, fun_prop]
lemma Susp.continuous_mk : Continuous (Susp.mk G) := continuous_quotient_mk'

lemma Susp.mk_surjective : Function.Surjective (Susp.mk G) := Quotient.mk_surjective

variable {G}

lemma Susp.mk_eq_mk_iff {x y : G × I} : Susp.mk G x = Susp.mk G y ↔ suspRel G x y :=
  Quotient.eq (r := suspSetoid G)

lemma Susp.mk_zero_eq (g h : G) : Susp.mk G (g, 0) = Susp.mk G (h, 0) :=
  Susp.mk_eq_mk_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

lemma Susp.mk_one_eq (g h : G) : Susp.mk G (g, 1) = Susp.mk G (h, 1) :=
  Susp.mk_eq_mk_iff.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

variable (G) [One G]

/-- The vertex `v₋`, the image of `G × {0}`; the basepoint of `S_G`. -/
def vMinus : Susp G := Susp.mk G (1, 0)

/-- The vertex `v₊`, the image of `G × {1}`. -/
def vPlus : Susp G := Susp.mk G (1, 1)

variable {G}

@[simp]
lemma Susp.mk_zero (g : G) : Susp.mk G (g, 0) = vMinus G := Susp.mk_zero_eq g 1

@[simp]
lemma Susp.mk_one (g : G) : Susp.mk G (g, 1) = vPlus G := Susp.mk_one_eq g 1

/-- For Hausdorff `G` the suspension is Hausdorff. -/
instance [T2Space G] : T2Space (Susp G) := by
  refine t2Space_quotient_of_saturated (suspSetoid G) fun x z hxz => ?_
  by_cases ht : x.2 = z.2
  · -- same height: the height is interior and the group coordinates differ
    have h0 : x.2 ≠ 0 := fun h => hxz (Or.inr (Or.inl ⟨h, ht ▸ h⟩))
    have h1 : x.2 ≠ 1 := fun h => hxz (Or.inr (Or.inr ⟨h, ht ▸ h⟩))
    have hg : x.1 ≠ z.1 := fun h => hxz (Or.inl (Prod.ext h ht))
    obtain ⟨V₁, V₂, hV₁, hV₂, hx, hz, hV⟩ := t2_separation hg
    let W : Set I := {s | s ≠ 0 ∧ s ≠ 1}
    have hW : IsOpen W := (isOpen_ne).inter isOpen_ne
    have sat : ∀ V : Set G, Saturated (suspSetoid G) (V ×ˢ W) := by
      rintro V a b (rfl | ⟨ha, -⟩ | ⟨ha, -⟩) hab
      · exact hab
      · exact absurd ha hab.2.1
      · exact absurd ha hab.2.2
    refine ⟨V₁ ×ˢ W, V₂ ×ˢ W, hV₁.prod hW, hV₂.prod hW, sat V₁, sat V₂, ⟨hx, h0, h1⟩,
      ⟨hz, ht ▸ h0, ht ▸ h1⟩, ?_⟩
    exact Set.disjoint_prod.2 (Or.inl hV)
  · -- different heights: separate by height
    obtain ⟨W₁, W₂, hW₁, hW₂, hx, hz, hW⟩ := t2_separation ht
    have sat : ∀ W : Set I, Saturated (suspSetoid G) (Prod.snd ⁻¹' W) := by
      intro W a b hab ha
      change b.2 ∈ W
      rw [← (suspRel.snd_eq hab)]
      exact ha
    exact ⟨_, _, hW₁.preimage continuous_snd, hW₂.preimage continuous_snd, sat W₁, sat W₂, hx, hz,
      hW.preimage _⟩

instance [CompactSpace G] : CompactSpace (Susp G) :=
  inferInstanceAs (CompactSpace (Quotient _))

/-- For locally compact Hausdorff `G`, the suspension is compactly generated. -/
instance [LocallyCompactSpace G] [T2Space G] : UCompactlyGeneratedSpace.{u} (Susp G) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} (Quotient _))

end Suspension

/-! ### The left translation action on the suspension -/

section Action

variable {G : Type u} [TopologicalSpace G] [Group G]

instance : SMul G (Susp G) where
  smul g := Quotient.map (fun x => (g * x.1, x.2)) (by
    rintro x y (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩))

lemma Susp.smul_mk (g : G) (x : G × I) : g • Susp.mk G x = Susp.mk G (g * x.1, x.2) := rfl

/-- The left translation action of `G` on `S_G`. -/
instance : MulAction G (Susp G) where
  one_smul q := by
    obtain ⟨x, rfl⟩ := Susp.mk_surjective G q
    rw [Susp.smul_mk, one_mul]
  mul_smul g h q := by
    obtain ⟨x, rfl⟩ := Susp.mk_surjective G q
    rw [Susp.smul_mk, Susp.smul_mk, Susp.smul_mk, mul_assoc]

/-- The action fixes the vertex `v₋`. -/
@[simp]
lemma smul_vMinus (g : G) : g • vMinus G = vMinus G :=
  Susp.mk_zero_eq (g * 1) 1

/-- **Continuity of the action.** For a locally compact group `G` (continuity of multiplication
suffices), the action `G × S_G ⟶ S_G` is continuous: translation on `G × [0,1]` is continuous and
the locally compact factor `G` lets it descend through the quotient (product quotient test). -/
instance continuousSMul_susp [ContinuousMul G] [LocallyCompactSpace G] :
    ContinuousSMul G (Susp G) where
  continuous_smul := (Susp.isQuotientMap_mk G).continuous_lift_prod_right
    (g := fun p : G × Susp G => p.1 • p.2) (by
      change Continuous fun p : G × (G × I) => Susp.mk G (p.1 * p.2.1, p.2.2)
      fun_prop)

instance continuousConstSMul_susp [ContinuousMul G] : ContinuousConstSMul G (Susp G) where
  continuous_const_smul g := (Susp.isQuotientMap_mk G).continuous_iff.2 (by
    change Continuous fun x : G × I => Susp.mk G (g * x.1, x.2)
    fun_prop)

end Action

/-! ### `n`-fold smash products in CGWH -/

section Smash

variable (Y : Type u) [TopologicalSpace Y] (y₀ : Y) (n : ℕ)

/-- The CGWH product `Y^n`: `Fin n → Y` with the k-ification of the product topology. -/
def KPi : Type u := Fin n → Y

instance : TopologicalSpace (KPi Y n) := compactlyGenerated.{u} (Fin n → Y)

instance : UCompactlyGeneratedSpace.{u} (KPi Y n) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (Fin n → Y)

/-- The underlying tuple of a point of the CGWH product. -/
def KPi.toPi : KPi Y n → (Fin n → Y) := id

/-- A tuple as a point of the CGWH product. -/
def KPi.ofPi : (Fin n → Y) → KPi Y n := id

@[simp] lemma KPi.toPi_ofPi (x : Fin n → Y) : KPi.toPi Y n (KPi.ofPi Y n x) = x := rfl
@[simp] lemma KPi.ofPi_toPi (x : KPi Y n) : KPi.ofPi Y n (KPi.toPi Y n x) = x := rfl

/-- The identity `KPi Y n ⟶ Y^n` (k-ification counit) is continuous. -/
lemma KPi.continuous_toPi : Continuous (KPi.toPi Y n) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (Fin n → Y)

/-- Functions into `KPi Y n` from a compactly generated space are continuous iff they are
continuous into the product. -/
lemma KPi.continuous_iff {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (f : T → KPi Y n) : Continuous f ↔ Continuous (KPi.toPi Y n ∘ f) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (Fin n → Y) f).symm

/-- The fat wedge: tuples with some coordinate at the basepoint. -/
def fatWedge : Set (KPi Y n) := {x | ∃ i, x i = y₀}

/-- The smash relation: collapse the fat wedge to a point. -/
def smashSetoid : Setoid (KPi Y n) where
  r x z := x = z ∨ (x ∈ fatWedge Y y₀ n ∧ z ∈ fatWedge Y y₀ n)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, fun {x z} h => ?_, fun {x y z} h₁ h₂ => ?_⟩
    · rcases h with h | h
      exacts [Or.inl h.symm, Or.inr ⟨h.2, h.1⟩]
    · rcases h₁ with rfl | ⟨h1, h2⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩

/-- **The `n`-fold smash product** `Y^{∧ n}` in pointed CGWH spaces: the quotient of the CGWH
product `KPi Y n` collapsing the fat wedge. -/
def Smash : Type u := Quotient (smashSetoid Y y₀ n)

instance : TopologicalSpace (Smash Y y₀ n) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The smash product is compactly generated. -/
instance : UCompactlyGeneratedSpace.{u} (Smash Y y₀ n) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} (Quotient _))

/-- The quotient map onto the smash product. -/
def Smash.mk : KPi Y n → Smash Y y₀ n := Quotient.mk _

lemma Smash.isQuotientMap_mk : IsQuotientMap (Smash.mk Y y₀ n) := isQuotientMap_quotient_mk'

@[continuity, fun_prop]
lemma Smash.continuous_mk : Continuous (Smash.mk Y y₀ n) := continuous_quotient_mk'

lemma Smash.mk_surjective : Function.Surjective (Smash.mk Y y₀ n) := Quotient.mk_surjective

/-- The basepoint of the smash product. -/
def Smash.base : Smash Y y₀ n := Smash.mk Y y₀ n (KPi.ofPi Y n fun _ => y₀)

variable {Y y₀ n}

lemma Smash.mk_eq_mk_iff {x z : KPi Y n} :
    Smash.mk Y y₀ n x = Smash.mk Y y₀ n z ↔ (smashSetoid Y y₀ n).r x z :=
  Quotient.eq (r := smashSetoid Y y₀ n)

/-- Every tuple with a coordinate at the basepoint maps to the basepoint. -/
lemma Smash.mk_eq_base {x : KPi Y n} (hx : x ∈ fatWedge Y y₀ n) :
    Smash.mk Y y₀ n x = Smash.base Y y₀ n := by
  exact Smash.mk_eq_mk_iff.2 (Or.inr ⟨hx, hx.choose, rfl⟩)

/-! #### The compact Hausdorff case -/

section Compact

variable [CompactSpace Y] [T2Space Y]

variable (Y n) in
/-- For compact Hausdorff `Y` the CGWH product is the ordinary product. -/
def KPi.homeomorphPi : KPi Y n ≃ₜ (Fin n → Y) where
  toFun := KPi.toPi Y n
  invFun := KPi.ofPi Y n
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := KPi.continuous_toPi Y n
  continuous_invFun := (KPi.continuous_iff Y n (T := Fin n → Y) (KPi.ofPi Y n)).2 continuous_id

instance : CompactSpace (KPi Y n) := (KPi.homeomorphPi Y n).symm.compactSpace

instance : T2Space (KPi Y n) := (KPi.homeomorphPi Y n).isEmbedding.t2Space

variable (y₀ n) in
lemma isClosed_fatWedge : IsClosed (fatWedge Y y₀ n) := by
  have : fatWedge Y y₀ n = ⋃ i, (fun x : KPi Y n => KPi.toPi Y n x i) ⁻¹' {y₀} := by
    ext x; simp [fatWedge, KPi.toPi]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_singleton.preimage ((continuous_apply i).comp (KPi.continuous_toPi Y n))

instance : CompactSpace (Smash Y y₀ n) := inferInstanceAs (CompactSpace (Quotient _))

/-- For compact Hausdorff `Y`, the smash product is Hausdorff. -/
instance : T2Space (Smash Y y₀ n) := by
  refine t2Space_quotient_of_saturated (smashSetoid Y y₀ n) fun x z hxz => ?_
  have hA := isClosed_fatWedge y₀ n (Y := Y)
  have hxz' : x ≠ z := fun h => hxz (Or.inl h)
  -- one open set contains the fat wedge, the other avoids it: both are saturated
  have satIn : ∀ U : Set (KPi Y n), fatWedge Y y₀ n ⊆ U → Saturated (smashSetoid Y y₀ n) U := by
    rintro U hU a b (rfl | ⟨-, hb⟩) _
    · assumption
    · exact hU hb
  have satOut : ∀ U : Set (KPi Y n), Disjoint U (fatWedge Y y₀ n) →
      Saturated (smashSetoid Y y₀ n) U := by
    rintro U hU a b (rfl | ⟨ha, -⟩) haU
    · exact haU
    · exact absurd ha (Set.disjoint_left.1 hU haU)
  by_cases hx : x ∈ fatWedge Y y₀ n
  · have hz : z ∉ fatWedge Y y₀ n := fun hz => hxz (Or.inr ⟨hx, hz⟩)
    obtain ⟨U, V, hU, hV, hAU, hzV, hUV⟩ :=
      normal_separation hA isClosed_singleton (Set.disjoint_singleton_right.2 hz)
    exact ⟨U, V, hU, hV, satIn U hAU,
      satOut V (Set.disjoint_of_subset_right hAU hUV.symm), hAU hx, hzV rfl, hUV⟩
  · obtain ⟨U, V, hU, hV, hxU, hAV, hUV⟩ :=
      normal_separation isClosed_singleton (hA.union isClosed_singleton)
        (Set.disjoint_singleton_left.2 (by
          rintro (h | h)
          · exact hx h
          · exact hxz' h))
    exact ⟨U, V, hU, hV,
      satOut U (Set.disjoint_of_subset_right (Set.subset_union_left.trans hAV) hUV),
      satIn V (Set.subset_union_left.trans hAV), hxU rfl, hAV (Or.inr rfl), hUV⟩

end Compact

/-! #### Coordinate action -/

section Coordinate

variable {H : Type*} [Monoid H] [MulAction H Y] (hfix : ∀ h : H, h • y₀ = y₀)
include hfix

/-- The coordinate action of `H^n` on `Y^{∧ n}`, for an action of `H` on `Y` fixing `y₀`. -/
def coordSMul (g : Fin n → H) : Smash Y y₀ n → Smash Y y₀ n :=
  Quotient.map (fun x : KPi Y n => KPi.ofPi Y n (fun i => g i • KPi.toPi Y n x i)) (by
    rintro x z (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨i, show g i • x i = y₀ by rw [hi, hfix]⟩,
        ⟨j, show g j • z j = y₀ by rw [hj, hfix]⟩⟩)

lemma coordSMul_mk (g : Fin n → H) (x : KPi Y n) :
    coordSMul hfix g (Smash.mk Y y₀ n x) =
      Smash.mk Y y₀ n (KPi.ofPi Y n (fun i => g i • KPi.toPi Y n x i)) :=
  rfl

/-- The coordinate action is an action of `H^n`. -/
@[instance_reducible]
def coordMulAction : MulAction (Fin n → H) (Smash Y y₀ n) where
  smul := coordSMul hfix
  one_smul q := by
    obtain ⟨x, rfl⟩ := Smash.mk_surjective Y y₀ n q
    change coordSMul hfix 1 _ = _
    rw [coordSMul_mk]
    simp only [Pi.one_apply, one_smul, KPi.ofPi_toPi]
  mul_smul g h q := by
    obtain ⟨x, rfl⟩ := Smash.mk_surjective Y y₀ n q
    change coordSMul hfix (g * h) _ = coordSMul hfix g (coordSMul hfix h _)
    rw [coordSMul_mk, coordSMul_mk, coordSMul_mk]
    simp only [Pi.mul_apply, mul_smul, KPi.toPi_ofPi]

end Coordinate

/-! #### Permutation action -/

section Permutation

/-- The coordinate permutation action of `Σ_n`: `(τ • x) i = x (τ⁻¹ i)`. -/
def permSMul (τ : Equiv.Perm (Fin n)) : Smash Y y₀ n → Smash Y y₀ n :=
  Quotient.map (fun x : KPi Y n => KPi.ofPi Y n (fun i => KPi.toPi Y n x (τ⁻¹ i))) (by
    rintro x z (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨⟨τ i, ?_⟩, ⟨τ j, ?_⟩⟩
      · change x (τ⁻¹ (τ i)) = y₀
        simpa using hi
      · change z (τ⁻¹ (τ j)) = y₀
        simpa using hj)

lemma permSMul_mk (τ : Equiv.Perm (Fin n)) (x : KPi Y n) :
    permSMul τ (Smash.mk Y y₀ n x) =
      Smash.mk Y y₀ n (KPi.ofPi Y n (fun i => KPi.toPi Y n x (τ⁻¹ i))) :=
  rfl

/-- The coordinate permutation action is an action of `Σ_n`. -/
instance permMulAction : MulAction (Equiv.Perm (Fin n)) (Smash Y y₀ n) where
  smul := permSMul
  one_smul q := by
    obtain ⟨x, rfl⟩ := Smash.mk_surjective Y y₀ n q
    change permSMul 1 _ = _
    rw [permSMul_mk]
    rfl
  mul_smul ρ τ q := by
    obtain ⟨x, rfl⟩ := Smash.mk_surjective Y y₀ n q
    change permSMul (ρ * τ) _ = permSMul ρ (permSMul τ _)
    rw [permSMul_mk, permSMul_mk, permSMul_mk]
    rfl

lemma permSMul_base (τ : Equiv.Perm (Fin n)) :
    permSMul τ (Smash.base Y y₀ n) = Smash.base Y y₀ n := rfl

end Permutation

end Smash

/-! ### The graded models `X_n(G)` -/

section Models

variable (G : Type u) [TopologicalSpace G] [Group G]

/-- **The models** `X_n(G)`: `X_0(G) = *` separately, and `X_n(G) = S_G^{∧ n}` for `n > 0`. -/
def X : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Smash (Susp G) (vMinus G) (n + 1)

instance instTopologicalSpaceX : (n : ℕ) → TopologicalSpace (X G n)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | n + 1 => inferInstanceAs (TopologicalSpace (Smash (Susp G) (vMinus G) (n + 1)))

/-- The basepoint of `X_n(G)`. -/
def X.base : (n : ℕ) → X G n
  | 0 => PUnit.unit
  | n + 1 => Smash.base (Susp G) (vMinus G) (n + 1)

/-- `X_0(G)` is the one-point space. -/
instance : Unique (X G 0) := inferInstanceAs (Unique PUnit)

/-- `X_{n+1}(G)` is the `(n+1)`-fold smash of `S_G`. -/
lemma X_succ (n : ℕ) : X G (n + 1) = Smash (Susp G) (vMinus G) (n + 1) := rfl

/-- The coordinate action of `G^{n+1}` on `X_{n+1}(G)`. -/
instance X.coordMulAction (n : ℕ) : MulAction (Fin (n + 1) → G) (X G (n + 1)) :=
  SuspensionSmash.coordMulAction (Y := Susp G) (y₀ := vMinus G) (n := n + 1) smul_vMinus

/-- The coordinate permutation action of `Σ_{n+1}` on `X_{n+1}(G)`. -/
instance X.permMulAction (n : ℕ) : MulAction (Equiv.Perm (Fin (n + 1))) (X G (n + 1)) :=
  SuspensionSmash.permMulAction (Y := Susp G) (y₀ := vMinus G) (n := n + 1)

/-- `X_{n+1}(G)` is compactly generated. -/
instance (n : ℕ) : UCompactlyGeneratedSpace.{u} (X G (n + 1)) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} (Smash (Susp G) (vMinus G) (n + 1)))

end Models

end SuspensionSmash

end StableAdams.ArithmeticFractureSquare
