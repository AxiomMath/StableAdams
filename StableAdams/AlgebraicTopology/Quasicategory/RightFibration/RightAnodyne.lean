module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Right anodyne maps and pushout-products

Right anodyne maps are the left lifting class of right fibrations; they contain the right horns
`Λ^i[n] ↪ Δ[n]`, `0 < i ≤ n`. A regular pairing all of whose attaching horns have nonzero index
presents a right anodyne inclusion. The regular pairings of `(Λ^k[m + 1] × ∂Δ[n]) ∪ (Δ[m + 1] × Λ…)`
used in Mathlib have this property for every `0 < k`: for `k ≤ m` the horns are inner, and for
`k = m + 1` the pairing is the reversal of one whose horns never have last index.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet

/-- Right anodyne maps: the left lifting class of right fibrations. -/
def rightAnodyne : MorphismProperty SSet.{u} := rightFibrations.llp

instance : rightAnodyne.{u}.IsMultiplicative := inferInstanceAs (rightFibrations.llp.IsMultiplicative)
instance : rightAnodyne.{u}.RespectsIso := inferInstanceAs (rightFibrations.llp.RespectsIso)
instance : rightAnodyne.{u}.IsStableUnderCobaseChange :=
  inferInstanceAs (rightFibrations.llp.IsStableUnderCobaseChange)
instance (J : Type) [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] :
    rightAnodyne.{u}.IsStableUnderTransfiniteCompositionOfShape J :=
  inferInstanceAs (rightFibrations.llp.IsStableUnderTransfiniteCompositionOfShape J)
instance : rightAnodyne.{u}.IsStableUnderCoproducts.{u} :=
  inferInstanceAs (rightFibrations.llp.IsStableUnderCoproducts)

lemma rightAnodyne.horn_ι {n : ℕ} (i : Fin (n + 2)) (h0 : 0 < i) : rightAnodyne.{u} Λ[n + 1, i].ι :=
  le_llp_rlp _ _ (rightHornInclusions.intro i h0)

lemma rightAnodyne_iff_rlp_rlp_eq : rightAnodyne.{u} = rightHornInclusions.rlp.llp := rfl

/-! ### Right anodyne maps are the saturation of the right horns -/

lemma rightHornInclusions_eq_iSup : rightHornInclusions.{u} =
    ⨆ (n : ℕ), MorphismProperty.ofHoms (fun p : {p : Fin (n + 2) // 0 < p} ↦ Λ[n + 1, p.1].ι) := by
  ext X Y f
  simp only [MorphismProperty.iSup_iff]
  constructor
  · rintro ⟨i, h0⟩
    exact ⟨_, MorphismProperty.ofHoms.mk (⟨i, h0⟩ : {p : Fin _ // 0 < p})⟩
  · rintro ⟨n, ⟨p⟩⟩
    exact rightHornInclusions.intro p.1 p.2

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance : MorphismProperty.IsSmall.{u} rightHornInclusions.{u} := by
  rw [rightHornInclusions_eq_iSup]
  have (n : ℕ) : MorphismProperty.IsSmall.{u}
      (MorphismProperty.ofHoms.{u} fun p : {p : Fin (n + 2) // 0 < p} ↦ Λ[n + 1, p.1].ι) :=
    isSmall_ofHoms ..
  exact isSmall_iSup _

instance : IsCardinalForSmallObjectArgument rightHornInclusions.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [rightHornInclusions_eq_iSup, MorphismProperty.iSup_iff] at hi
      obtain ⟨n, ⟨i⟩⟩ := hi
      infer_instance
    infer_instance

instance : HasSmallObjectArgument.{u} rightHornInclusions.{u} where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-! ### The index of a reversed pairing -/

namespace SimplexIndex

variable {X : SSet.{u}} {x y : X.S}

lemma index_op (hxy : x.IsUniquelyCodimOneFace y) {d : ℕ} (hd : x.dim = d) :
    hxy.op.index hd = (hxy.index hd).rev := by
  obtain ⟨dx, x, rfl⟩ := x.mk_surjective
  obtain ⟨dy, y, rfl⟩ := y.mk_surjective
  obtain rfl : dy = dx + 1 := hxy.dim_eq
  obtain rfl : dx = d := hd
  symm
  refine (hxy.op.δ_eq_iff rfl _).1 ?_
  change X.op.δ (hxy.index rfl).rev (opObjEquiv.symm y) = opObjEquiv.symm x
  rw [op_δ, Fin.rev_rev, Equiv.apply_symm_apply]
  congr 1
  simpa using hxy.δ_index rfl

end SimplexIndex

/-! ### Right pairings -/

variable {X : SSet.{u}} {A : X.Subcomplex}

/-- A pairing all of whose attaching horns have nonzero index. -/
class PairingIsRight (P : A.Pairing) [P.IsProper] : Prop where
  ne_zero (x : P.II) {d : ℕ} (hd : x.1.dim = d) : (P.isUniquelyCodimOneFace x).index hd ≠ 0

/-- A pairing none of whose attaching horns has last index. -/
class PairingIsLeft (P : A.Pairing) [P.IsProper] : Prop where
  ne_last (x : P.II) {d : ℕ} (hd : x.1.dim = d) : (P.isUniquelyCodimOneFace x).index hd ≠ Fin.last _

instance (P : A.Pairing) [P.IsProper] [P.IsInner] : PairingIsRight P := ⟨Subcomplex.Pairing.IsInner.ne_zero⟩

/-- **A regular right pairing presents a right anodyne inclusion.** -/
lemma Pairing.rightAnodyne (P : A.Pairing) [P.IsRegular] [PairingIsRight P] : rightAnodyne A.ι :=
  transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
        (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [pushouts_le_iff, coproducts_le_iff]
      rintro _ _ _ ⟨c⟩
      exact rightAnodyne.horn_ι c.index (Fin.pos_iff_ne_zero.mpr (PairingIsRight.ne_zero c.s rfl))⟩

/-! ### Transport of the index conditions -/

set_option backward.isDefEq.respectTransparency false in
instance pairingIsRight_op (P : A.Pairing) [P.IsProper] [PairingIsLeft P] : PairingIsRight P.op where
  ne_zero x d hd h' := by
    have hP := PairingIsLeft.ne_last (P := P) ⟨_, x.2⟩ hd
    have h2 := SimplexIndex.index_op (P.isUniquelyCodimOneFace ⟨_, x.2⟩) hd
    have h3 : ((P.isUniquelyCodimOneFace ⟨_, x.2⟩).op).index hd = 0 := h'
    rw [h2] at h3
    apply hP
    rw [← Fin.rev_rev ((P.isUniquelyCodimOneFace ⟨_, x.2⟩).index hd), h3, Fin.rev_zero]

set_option backward.isDefEq.respectTransparency false in
instance pairingIsRight_ofIso {Y : SSet.{u}} (P : A.Pairing) [P.IsProper] [PairingIsRight P] (e : Y ≅ X)
    {B : Y.Subcomplex} (hA : A.preimage e.hom = B) : PairingIsRight (P.ofIso e hA) where
  ne_zero := by
    rintro ⟨b, hb⟩ d hd
    obtain ⟨a, rfl⟩ := (Subcomplex.N.orderIsoOfIso e hA).symm.surjective b
    simp only [Subcomplex.Pairing.ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hb
    simpa only [P.ofIso_index e hA ⟨a, hb⟩ hd] using PairingIsRight.ne_zero ⟨a, hb⟩ hd

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma pairingCore_pairingIsLeft (h : A.PairingCore) [h.IsProper] (hl : ∀ s, h.index s ≠ Fin.last _) :
    PairingIsLeft h.pairing where
  ne_last x := by
    obtain ⟨s, rfl⟩ := h.equivII.surjective x
    rintro _ rfl
    simpa using hl s

/-! ### Union-products with right horns -/

namespace prodStdSimplex

set_option backward.isDefEq.respectTransparency.types false in
lemma pairing_isRight {m : ℕ} (k : Fin (m + 2)) (h0 : 0 < k) (n : ℕ) :
    PairingIsRight (prodStdSimplex.pairing.{u} k n) := by
  by_cases hk : k = Fin.last (m + 1)
  · subst hk
    have := pairingCore_pairingIsLeft (prodStdSimplex.pairingCore.{u} (0 : Fin (m + 1)) n)
      (fun s => by simp [prodStdSimplex.pairingCore])
    unfold prodStdSimplex.pairing
    simp only [↓reduceDIte]
    infer_instance
  · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero
      (Fin.ne_zero_of_lt (show (0 : Fin (m + 1)) < k from Fin.castSucc_pos_iff.mp h0))
    rw [← Fin.succ_castSucc]
    infer_instance

end prodStdSimplex

lemma rightAnodyne_unionProd_horn_ι {m : ℕ} (k : Fin (m + 2)) (h0 : 0 < k) (n : ℕ) :
    rightAnodyne (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).ι := by
  have := prodStdSimplex.pairing_isRight.{u} k h0 n
  exact Pairing.rightAnodyne (prodStdSimplex.pairing k n)

/-! ### Pushout-products -/

section

variable {X₁ X₂ Y₁ Y₂ E B : SSet.{u}} {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂} {p : E ⟶ B}

/-- **The relative mapping map of a mono into a right fibration is a right fibration.** -/
lemma rightFibration_pullbackObjObjπ [Mono i] (hp : rightFibrations p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) : rightFibrations sq₁₃.π := by
  intro _ _ _ hk
  obtain ⟨k, h0⟩ := hk
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i Λ[_, k].ι
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  suffices rightAnodyne sq₁₂.ι from this _ hp
  intro E B p hp
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom Λ[_, k].ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (MorphismProperty.monomorphisms _).rlp sq₁₃'.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact rightAnodyne_unionProd_horn_ι k h0 n _ hp

/-- **The pushout-product of a monomorphism with a right anodyne map is right anodyne.** -/
lemma rightAnodyne_pushoutObjObjι (sq₁₂ : (curriedTensor _).PushoutObjObj i j) [Mono i]
    (hj : rightAnodyne j) : rightAnodyne sq₁₂.ι := by
  intro E B p hp
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃]
  exact hj _ (rightFibration_pullbackObjObjπ hp sq₁₃)

/-- The same with the factors exchanged. -/
lemma rightAnodyne_pushoutObjObjι' (sq₁₂ : (curriedTensor _).PushoutObjObj i j) [Mono j]
    (hi : rightAnodyne i) : rightAnodyne sq₁₂.ι := by
  refine ((rightAnodyne.{u}).arrow_mk_iso_iff ?_).1 (rightAnodyne_pushoutObjObjι sq₁₂.flipTensor hi)
  exact Arrow.isoMk (Iso.refl _) (β_ _ _)

end

lemma rightAnodyne_unionProd_ι {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    (hB : rightAnodyne B.ι) : rightAnodyne (A.unionProd B).ι :=
  rightAnodyne_pushoutObjObjι (Subcomplex.unionProd.pushoutObjObj A B) hB

/-- **The final cylinder** `(C × {1}) ∪ (A × Δ[1]) ↪ C × Δ[1]` is right anodyne for every
subcomplex `A ⊆ C`. -/
theorem rightAnodyne_finalCylinder {C : SSet.{u}} (A : C.Subcomplex) :
    rightAnodyne (A.unionProd (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)).ι :=
  rightAnodyne_unionProd_ι A _ (rightAnodyne.horn_ι (n := 0) 1 (by decide))

end StableAdams.SectionedFibrationClassification
