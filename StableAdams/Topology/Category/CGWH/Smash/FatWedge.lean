module

public import StableAdams.Topology.Category.CGWH.Smash.Finite
import all Mathlib.Basic.Real.Basic
import all Mathlib.NumberTheory.Padics.Measure.Basic
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import StableAdams.Topology.Homotopy.Cofibration.PointHEP
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Compactness.CompactlyGenerated.UniverseChange
public import StableAdams.Topology.Homotopy.Cofibration.PointClosedHEP
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fat wedge of a finite k-product and the topology of the finite smash

For a finite family of closed HEP inclusions `Aᵢ ⊂ Xᵢ` with regular NDR data `(uᵢ, hᵢ)`,
the fat wedge `{x | ∃ i, xᵢ ∈ Aᵢ}` of the product has regular NDR data
`U(x) = minᵢ uᵢ(xᵢ)`, `H(x, t)ᵢ = hᵢ(xᵢ, min 1 (t U(x) / uᵢ(xᵢ)))`, so it is a closed HEP
inclusion for targets in every universe. For Hausdorff factors the data pass to the k-product
`𝐤(∏ Xᵢ)` (Mathlib's compact coherentification), since `𝐤(∏ Xᵢ) × I` is compactly generated.

Let `X : ι → Type u` be a finite family of Hausdorff spaces with basepoints `x₀ᵢ` that are well
pointed, i.e. point cofibrations for targets in the universe `u` of the factors
(`PointHEP.{u}`; by the equivalence with regular NDR data this is the same as
well-pointedness in any universe containing `u`). Then the actual fat wedge
`{x | ∃ i, xᵢ = x₀ᵢ}` of the k-product `KProd X` is a closed HEP inclusion for targets in every
universe `w`, and the actual smash `KSmash X x₀` is Hausdorff and compactly generated, with closed
quotient basepoint that is a point cofibration for targets in every universe `w`.
-/

open Topology Set unitInterval CompactCoherentification StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

universe u w

/-! ### Regular NDR data for the fat wedge of a finite product -/

section FatWedge

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- The fat wedge `{x | ∃ i, xᵢ ∈ Aᵢ}` of a family of subspaces. -/
def fatWedge (A : ∀ i, Set (X i)) : Set (∀ i, X i) := {x | ∃ i, x i ∈ A i}

variable {A : ∀ i, Set (X i)} (D : ∀ i, NDRPair (A i))

/-- The zero-set function `U(x) = minᵢ uᵢ(xᵢ)` of the fat wedge. -/
def fatU : C(∀ i, X i, I) :=
  ⟨fun x => Finset.univ.inf fun i => (D i).u (x i),
    Continuous.finset_inf_apply fun i _ => (D i).u.continuous.comp (continuous_apply i)⟩

lemma fatU_le (x : ∀ i, X i) (i : ι) : fatU D x ≤ (D i).u (x i) :=
  Finset.inf_le (Finset.mem_univ i)

lemma exists_fatU_eq (x : ∀ i, X i) (hx : fatU D x < 1) : ∃ i, fatU D x = (D i).u (x i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact absurd hx (by simp [fatU, Finset.univ_eq_empty])
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
      fun i => (D i).u (x i)
    exact ⟨i, hi⟩

lemma fatU_eq_zero_iff (x : ∀ i, X i) : fatU D x = 0 ↔ x ∈ fatWedge A := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_fatU_eq D x (by rw [h]; exact zero_lt_one)
    exact ⟨i, ((D i).u_eq_zero_iff _).1 (hi ▸ h)⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm ((fatU_le D x i).trans (((D i).u_eq_zero_iff _).2 hi).le)
      (unitInterval.nonneg _)

/-- Regular NDR data for the fat
wedge, the coordinate deformations running for the clamped times `t U(x) / uᵢ(xᵢ)`. -/
def ndrFatWedge : NDRPair (fatWedge A) where
  u := fatU D
  h := ⟨fun q i => (D i).h (q.1 i, projI ((q.2 : ℝ) * fatU D q.1 / (D i).u (q.1 i))),
    continuous_pi fun i => continuous_rescale (D i).h (D i).u (D i).h_stationary
      (g := fun q : (∀ i, X i) × I => q.1 i) (n := fun q => (q.2 : ℝ) * fatU D q.1)
      ((continuous_apply i).comp continuous_fst) (by fun_prop)⟩
  preimage_zero := by ext x; exact fatU_eq_zero_iff D x
  h_zero := fun x => by funext i; simp [(D i).h_zero, projI_zero]
  h_fix := fun x hx t => by
    have hU : fatU D x = 0 := (fatU_eq_zero_iff D x).2 hx
    funext i
    simp [hU, (D i).h_zero, projI_zero]
  h_mem := fun x t h1 ht => by
    obtain ⟨k, hk⟩ := exists_fatU_eq D x h1
    refine ⟨k, ?_⟩
    simp only [ContinuousMap.coe_mk]
    by_cases h0 : (D k).u (x k) = 0
    · have hx : x k ∈ A k := ((D k).u_eq_zero_iff _).1 h0
      rw [(D k).h_fix _ hx]; exact hx
    · have hpos : (0 : ℝ) < (D k).u (x k) :=
        lt_of_le_of_ne ((D k).u (x k)).2.1 fun h => h0 (Subtype.ext h.symm)
      rw [hk, mul_div_assoc, div_self hpos.ne', mul_one, projI_coe]
      exact (D k).h_mem _ _ (hk ▸ h1) (hk ▸ ht)

end FatWedge

/-! ### Passing to the k-product -/

section KTransfer

variable {P : Type u} [TopologicalSpace P] [T2Space P]

/-- Jointly continuous homotopies of `P` are jointly continuous homotopies of `𝐤P`, as
`𝐤P × I` is compactly generated. -/
lemma continuous_kHtpy' (h : C(P × I, P)) :
    Continuous fun q : 𝐤P × I => CompactCoherentification.mk P (h ((CompactCoherentification.mk P).symm q.1, q.2)) := by
  have : UCompactlyGeneratedSpace.{u} (𝐤P) := inferInstance
  have : UCompactlyGeneratedSpace.{u} (𝐤P × I) := uCompactlyGeneratedSpace_prod
  refine continuous_from_uCompactlyGeneratedSpace _ fun S γ => ?_
  rw [continuous_rng_of_compactSpace]
  exact h.continuous.comp ((continuous_mk_symm.comp (continuous_fst.comp γ.continuous)).prodMk
    (continuous_snd.comp γ.continuous))

/-- Regular NDR data pass from `P` to its k-ification `𝐤P`. -/
def ndrToCC {A : Set P} (D : NDRPair A) :
    NDRPair ((CompactCoherentification.mk P).symm ⁻¹' A : Set (𝐤P)) where
  u := D.u.comp ⟨_, continuous_mk_symm⟩
  h := ⟨fun q => CompactCoherentification.mk P (D.h ((CompactCoherentification.mk P).symm q.1, q.2)),
    continuous_kHtpy' D.h⟩
  preimage_zero := by
    ext q
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff]
    exact D.u_eq_zero_iff _
  h_zero := fun q => by simp [D.h_zero]
  h_fix := fun q hq t => by
    change CompactCoherentification.mk P (D.h ((CompactCoherentification.mk P).symm q, t)) = q
    rw [D.h_fix ((CompactCoherentification.mk P).symm q) hq t]; simp
  h_mem := fun q t h1 ht => by
    simpa using D.h_mem ((CompactCoherentification.mk P).symm q) t h1 ht

end KTransfer

/-! ### The fat wedge of the k-product and the topology of the smash -/

section KSmash

variable {ι : Type} [Fintype ι] (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (x₀ : ∀ i, X i)

/-- The actual fat wedge `{x | ∃ i, xᵢ = x₀ᵢ}` of the k-product. -/
def kFatWedge : Set (KProd X) :=
  (CompactCoherentification.mk _).symm ⁻¹' fatWedge fun i => ({x₀ i} : Set (X i))

omit [Fintype ι] [∀ i, TopologicalSpace (X i)] in
lemma mem_kFatWedge (a : KProd X) :
    a ∈ kFatWedge X x₀ ↔ ∃ i, ((CompactCoherentification.mk _).symm a) i = x₀ i := Iff.rfl

variable {X x₀} [∀ i, T2Space (X i)] (hX : ∀ i, PointHEP.{u} (X i) (x₀ i))
include hX

/-- Regular NDR data for the actual fat wedge of the k-product. -/
noncomputable def ndrKFatWedge : NDRPair (kFatWedge X x₀) :=
  ndrToCC (ndrFatWedge fun i => ((hX i).nonempty_ndr).some)

/-- The actual fat wedge
`{x | ∃ i, xᵢ = x₀ᵢ}` of the k-product of well-pointed Hausdorff spaces is a closed HEP inclusion,
for targets in every universe `w`. -/
theorem isClosedHEP_kFatWedge : IsClosedHEP.{w} (kFatWedge X x₀) :=
  (ndrKFatWedge hX).isClosedHEP

omit [Fintype ι] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] hX in
lemma kSmash_mk_eq_iff (a b : KProd X) :
    (Quotient.mk (kSmashSetoid X x₀) a = Quotient.mk _ b) ↔
      a = b ∨ (a ∈ kFatWedge X x₀ ∧ b ∈ kFatWedge X x₀) := by
  rw [Quotient.eq]
  change ((CompactCoherentification.mk _).symm a = (CompactCoherentification.mk _).symm b ∨ _) ↔ _
  rw [(CompactCoherentification.mk _).symm.injective.eq_iff]
  rfl

omit [Fintype ι] [∀ i, T2Space (X i)] hX in
/-- The smash quotient map. -/
lemma isQuotientMap_kSmash : IsQuotientMap (Quotient.mk (kSmashSetoid X x₀)) :=
  isQuotientMap_quotient_mk'

omit [Fintype ι] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] hX in
lemma base_mem_kFatWedge [Nonempty ι] :
    CompactCoherentification.mk _ x₀ ∈ kFatWedge X x₀ := ⟨Classical.arbitrary ι, rfl⟩

omit [Fintype ι] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] hX in
/-- For a nonempty family the class of the basepoint tuple is exactly the fat wedge. -/
lemma kSmash_base_preimage [Nonempty ι] :
    Quotient.mk (kSmashSetoid X x₀) ⁻¹' {KSmash.mk X x₀ x₀} = kFatWedge X x₀ := by
  ext a
  simp only [mem_preimage, mem_singleton_iff, KSmash.mk]
  rw [kSmash_mk_eq_iff]
  constructor
  · rintro (rfl | ⟨ha, -⟩)
    · exact base_mem_kFatWedge
    · exact ha
  · intro ha
    exact Or.inr ⟨ha, base_mem_kFatWedge⟩

/-- For a nonempty family the
smash basepoint is closed and a point cofibration for targets in every universe `w`. -/
theorem kSmash_base_pointHEP [Nonempty ι] : PointHEP.{w} (KSmash X x₀) (KSmash.mk X x₀ x₀) := by
  refine ⟨?_, fun Y _ F H hH => ?_⟩
  · rw [← isQuotientMap_kSmash.isClosed_preimage, kSmash_base_preimage]
    exact (ndrKFatWedge hX).isClosed
  have hFW : ∀ a ∈ kFatWedge X x₀, F (Quotient.mk _ a) = H 0 := fun a ha => by
    rw [hH]; congr 1
    exact (kSmash_mk_eq_iff a _).2 (Or.inr ⟨ha, base_mem_kFatWedge⟩)
  obtain ⟨E, hE0, hEW⟩ := (isClosedHEP_kFatWedge.{u, w} hX).2 Y
    (F.comp ⟨_, continuous_quotient_mk'⟩) ⟨fun p => H p.2, by fun_prop⟩
    (fun a => (hFW a.1 a.2).symm)
  let G : KSmash X x₀ × I → Y := fun p => Quotient.liftOn p.1 (fun z => E (z, p.2)) fun a b hab => by
    rcases (kSmash_mk_eq_iff a b).1 (Quotient.sound hab) with rfl | ⟨haW, hbW⟩
    · rfl
    · exact (hEW ⟨a, haW⟩ p.2).trans (hEW ⟨b, hbW⟩ p.2).symm
  have hG : Continuous G := isQuotientMap_kSmash.continuous_lift_prod_left (g := G) E.continuous
  refine ⟨⟨G, hG⟩, fun q => ?_, fun t => hEW ⟨_, base_mem_kFatWedge⟩ t⟩
  induction q using Quotient.ind
  exact hE0 _

end KSmash

end StableAdams.AlgebraicPermutativeCategories

end
