module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LaxTopChain
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.ChartedFiberArrows
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiberEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseProjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre of a native May Grothendieck arrow as a power operator of its label family

`(mayOperatorBarGrothArrowAt X θ s).fiber` is by definition `mayOperatorBarRetaggedArrow X θ s`, whose
`j`-th component is the conjugate, by the slot charts, of
`maySingularPowerOperatorOfSimplex X θ (mayOperatorBarFiberRanks X s (θ 0) j) (label family of s)`.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

/-! ### The label family of a fibre, indexed by the sum of its rank list -/

/-- The fibre label family of `s` at `(i, j)`, as a family in `SM X (sum of the fibre ranks)`. -/
def mayOperatorBarRankLabel {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    C(simplexParameter q, SM X (mayOperatorBarFiberRanks X s i j).sum) :=
  (mayOperatorBarFiberRanks_sum X s i j).symm ▸ mayOperatorBarFiberLabel X s i j

theorem labelCast_heq {q a b : ℕ} (e : a = b) (f : C(simplexParameter q, SM X a)) :
    HEq (e ▸ f : C(simplexParameter q, SM X b)) f := by
  cases e
  rfl

theorem mayOperatorBarRankLabel_heq {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (q + 1)) (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    HEq (mayOperatorBarRankLabel X s i j) (mayOperatorBarFiberLabel X s i j) :=
  labelCast_heq X _ _

variable [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

/-! ### The Grothendieck arrow, by definition -/

theorem mayOperatorBarGrothArrowAt_base {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    (mayOperatorBarGrothArrowAt X θ s).base = mayOperatorBarSkip X s (θ.toOrderHom 0) := rfl

theorem mayOperatorBarGrothArrowAt_fiber {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    (mayOperatorBarGrothArrowAt X θ s).fiber = mayOperatorBarRetaggedArrow X θ s := rfl

/-- The fibre arrow is literally the power operator of the label family. -/
theorem mayOperatorBarFiberArrow_eq_operator {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    mayOperatorBarFiberArrow X θ s j =
      maySingularPowerOperatorOfSimplex X θ (mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j)
        (mayOperatorBarRankLabel X s (θ.toOrderHom 0) j) := rfl

/-! ### A single grade block of positive rank -/

private theorem chart_pos_aux (q r n k : ℕ) (hk : k = n + 1)
    (f : orderedSpectrum (([k].map (maySingularPower (smallPointed X))).map
      (ptCotensor (Δ[q] : SSet.{0}))) ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) [k].sum)))
    (f' : orderedSpectrum [ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) (n + 1))] ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) (n + 1))))
    (hf : HEq f f') (m : ℕ) (e : [k].sum = m) :
    Arrow.mk ((tensorIso (powerSlotSpectrumCotensorIso X q k) (Iso.refl (𝟙_ CofSp))).hom ≫ f ≫ eqToHom
      (congrArg (fun n ↦ asCofSpectrum
        (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n))) e)) = Arrow.mk f' := by
  subst hk
  subst e
  cases eq_of_heq hf
  have hU : (tensorIso (powerSlotSpectrumCotensorIso X q (n + 1)) (Iso.refl (𝟙_ CofSp))).hom = 𝟙 _ := by
    change 𝟙 _ ⊗ₘ 𝟙 _ = _
    exact id_tensorHom_id _ _
  rw [hU]
  exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f'))

/-- The chart computation of `nativeFiberChart_eq_arrow` for a single block of any positive
rank and any index type. -/
theorem nativeFiberChart_eq_arrow_pos {ι : Type} (q r : ℕ) (rank : ι → ℕ) (l : List ι) (i : ι)
    (n : ℕ) (hl : l = [i]) (hr : rank i = n + 1) (m : ℕ) (e : (l.map rank).sum = m)
    (f : orderedSpectrum (((l.map rank).map (maySingularPower (smallPointed X))).map
      (ptCotensor (Δ[q] : SSet.{0}))) ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) (l.map rank).sum)))
    (f' : orderedSpectrum [ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) (n + 1))] ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) (n + 1))))
    (hf : HEq f f') :
    Arrow.mk ((powerSlotSpectrumTensorIso X q rank l).hom ≫ f ≫ eqToHom
      (congrArg (fun n ↦ asCofSpectrum
        (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n))) e)) = Arrow.mk f' := by
  subst hl
  exact chart_pos_aux X q r n (rank i) hr f f' hf m e

theorem nativePowerOperator_singleton_heq {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) {is : List ℕ} {k : ℕ}
    (hk : is = [k]) (a : C(simplexParameter q, SM X is.sum)) (g : C(simplexParameter q, SM X k))
    (h : HEq a g) :
    HEq (maySingularPowerOperatorOfSimplex X θ is a) (maySingularPowerOperatorOfSimplex X θ [k] g) := by
  subst hk
  cases eq_of_heq h
  rfl

/-- The fibre arrow of a single grade block `i` of rank `k`: the operator of `[k]`. -/
theorem mayOperatorBarFiberArrow_singleBlock {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n)
    (i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n) (k : ℕ)
    (hl : fibL (fun k ↦ (mayOperatorBarSkip X s (θ.toOrderHom 0)).down.1 k.succ) j.succ = [i])
    (hk : (mayOperatorBarGrade X s).1 i.succ = k)
    (g : C(simplexParameter q, SM X k))
    (hg : HEq g (mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j)) :
    HEq (mayOperatorBarFiberArrow X θ s j) (maySingularPowerOperatorOfSimplex X θ [k] g) := by
  have hR : mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j = [k] :=
    (congrArg (fun l ↦ l.map (fun k ↦ (mayOperatorBarGrade X s).1 k.succ)) hl).trans
      (congrArg (fun a ↦ [a]) hk)
  exact nativePowerOperator_singleton_heq X θ hR _ g
    ((mayOperatorBarRankLabel_heq X s (θ.toOrderHom 0) j).trans hg.symm)

set_option maxHeartbeats 1000000 in
/-- **Single block, positive rank.** If the fibre of the tag map over `j` is the single grade
block `i`, of rank `n + 1`, the `j`-th component of the fibre of the Grothendieck arrow, read
through the target chart, is (as an arrow) any operator `f'` to which the fibre arrow is `HEq`. -/
theorem mayOperatorBarGrothArrowAt_fiber_singleBlock_of_heq {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n)
    (i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n) (n : ℕ)
    (hl : fibL (fun k ↦ (mayOperatorBarSkip X s (θ.toOrderHom 0)).down.1 k.succ) j.succ = [i])
    (hk : (mayOperatorBarGrade X s).1 i.succ = n + 1)
    (f' : orderedSpectrum [ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) (n + 1))] ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) (n + 1))))
    (hf : HEq (mayOperatorBarFiberArrow X θ s j) f') :
    Arrow.mk ((mayOperatorBarGrothArrowAt X θ s).fiber j ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)).X j).hom ≫
        (powerSlotSpectrumCotensorIso X r
          ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ)).hom) = Arrow.mk f' :=
  (congrArg Arrow.mk (nativeMayRetaggedArrow_fiberEvaluation X θ s j)).trans
    (nativeFiberChart_eq_arrow_pos X q r
      (fun k : Fin (ULift.down (mayOperatorBarFirstTag X s)).n ↦ (mayOperatorBarGrade X s).1 k.succ)
      (fibL (fun k ↦ (mayOperatorBarSkip X s (θ.toOrderHom 0)).down.1 k.succ) j.succ) i n hl hk _
      (mayOperatorBarFiberRank_target X θ s j) (mayOperatorBarFiberArrow X θ s j) f' hf)

/-- **Single block, positive rank, in terms of the label family of `s`.** -/
theorem mayOperatorBarGrothArrowAt_fiber_singleBlock {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n)
    (i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n) (n : ℕ)
    (hl : fibL (fun k ↦ (mayOperatorBarSkip X s (θ.toOrderHom 0)).down.1 k.succ) j.succ = [i])
    (hk : (mayOperatorBarGrade X s).1 i.succ = n + 1)
    (g : C(simplexParameter q, SM X (n + 1)))
    (hg : HEq g (mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j)) :
    Arrow.mk ((mayOperatorBarGrothArrowAt X θ s).fiber j ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)).X j).hom ≫
        (powerSlotSpectrumCotensorIso X r
          ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ)).hom) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X θ [n + 1] g) :=
  mayOperatorBarGrothArrowAt_fiber_singleBlock_of_heq X θ s j i n hl hk _
    (mayOperatorBarFiberArrow_singleBlock X θ s j i (n + 1) hl hk g hg)

/-! ### Simplices over the unary tag -/

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
theorem fibL_of_arrow_id {a b : CoCart.FinS.{1}} (d : a ⟶ b)
    (hd : Arrow.mk d = Arrow.mk (𝟙 (CoCart.pt.{1} 1))) (j : Fin (ULift.down b).n) :
    ∃ i : Fin (ULift.down a).n, fibL (fun k ↦ d.down.1 k.succ) j.succ = [i] := by
  have ha : a = CoCart.pt.{1} 1 := congrArg Arrow.left hd
  have hb : b = CoCart.pt.{1} 1 := congrArg Arrow.right hd
  subst ha
  subst hb
  have h : d = 𝟙 _ := Arrow.mk_injective _ _ hd
  subst h
  exact ⟨j, fib_succ j⟩

/-- **Unary tag, positive rank.** If the tag map of `s` from vertex `0` to vertex `θ 0` is the
identity of `pt 1` and the grade of `s` is `n + 1`, the fibre of the Grothendieck arrow, read
through the target chart, is the power operator of `[n + 1]` and the label family of `s`. -/
theorem mayOperatorBarGrothArrowAt_fiber_unary {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (hd : Arrow.mk (mayOperatorBarSkip X s (θ.toOrderHom 0)) = Arrow.mk (𝟙 (CoCart.pt.{1} 1)))
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) (n : ℕ)
    (hk : ∀ i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n,
      (mayOperatorBarGrade X s).1 i.succ = n + 1)
    (g : C(simplexParameter q, SM X (n + 1)))
    (hg : HEq g (mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j)) :
    Arrow.mk ((mayOperatorBarGrothArrowAt X θ s).fiber j ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)).X j).hom ≫
        (powerSlotSpectrumCotensorIso X r
          ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ)).hom) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X θ [n + 1] g) := by
  obtain ⟨i, hl⟩ := fibL_of_arrow_id (mayOperatorBarSkip X s (θ.toOrderHom 0)) hd j
  exact mayOperatorBarGrothArrowAt_fiber_singleBlock X θ s j i n hl (hk i) g hg

/-! ### The frame bar edge of any positive rank -/

section frame

variable (J : Vec 1) (g : GK (rankOneFactors X J))

theorem mayF4RetaggedEvaluation_eq_fiber (v : ⦋0⦌ ⟶ ⦋1⦌)
    (i : Fin (ULift.down (mayOperatorBarTagAt X (mayF4BarEdge X J g) (v.toOrderHom 0))).n) :
    mayF4RetaggedEvaluation X J g v i =
      (mayOperatorBarGrothArrowAt X v (mayF4BarEdge X J g)).fiber i ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map v.op (mayF4BarEdge X J g))).X i).hom ≫
        (powerSlotSpectrumCotensorIso X 0
          ((mayOperatorBarGrade X ((mayOperatorBar X).map v.op (mayF4BarEdge X J g))).1 i.succ)).hom :=
  rfl

end frame

/-! ### The chart-free form: the fibre component itself -/

private theorem arrow_of_chart {C : Type*} [Category C] {A B D A' D' : C} (F : A ⟶ B) (χ : B ≅ D)
    (P : A' ⟶ D') (hD : D' = D) (h : Arrow.mk (F ≫ χ.hom) = Arrow.mk P) :
    Arrow.mk F = Arrow.mk (P ≫ eqToHom hD ≫ χ.inv) := by
  subst hD
  obtain ⟨hA, _, he⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  subst hA
  have he' : F ≫ χ.hom = P := by simpa using he
  subst he'
  simp

/-- The grade of the face `θ^* s` at a block whose fibre is the single grade block `i` of `s`. -/
theorem mayOperatorBarFaceGrade_singleBlock {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n)
    (i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n) (k : ℕ)
    (hl : fibL (fun k ↦ (mayOperatorBarSkip X s (θ.toOrderHom 0)).down.1 k.succ) j.succ = [i])
    (hk : (mayOperatorBarGrade X s).1 i.succ = k) :
    k = (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ := by
  have hR : mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j = [k] :=
    (congrArg (fun l ↦ l.map (fun k ↦ (mayOperatorBarGrade X s).1 k.succ)) hl).trans
      (congrArg (fun a ↦ [a]) hk)
  have h := mayOperatorBarFiberRank_target X θ s j
  rw [hR] at h
  simpa using h

/-- **Single block, positive rank, chart-free.** The `j`-th component of the fibre of the
Grothendieck arrow is the power operator of the label family followed by the inverse target
chart. -/
theorem mayOperatorBarGrothArrowAt_fiber_singleBlock_arrow {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n)
    (i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n) (n : ℕ)
    (hl : fibL (fun k ↦ (mayOperatorBarSkip X s (θ.toOrderHom 0)).down.1 k.succ) j.succ = [i])
    (hk : (mayOperatorBarGrade X s).1 i.succ = n + 1)
    (g : C(simplexParameter q, SM X (n + 1)))
    (hg : HEq g (mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j)) :
    Arrow.mk ((mayOperatorBarGrothArrowAt X θ s).fiber j) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X θ [n + 1] g ≫
        eqToHom (congrArg (fun n ↦ asCofSpectrum
          (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n)))
          (mayOperatorBarFaceGrade_singleBlock X θ s j i (n + 1) hl hk)) ≫
        (powerSlotSpectrumCotensorIso X r
          ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ)).inv ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)).X j).inv) := by
  have h := mayOperatorBarGrothArrowAt_fiber_singleBlock X θ s j i n hl hk g hg
  have h' := arrow_of_chart ((mayOperatorBarGrothArrowAt X θ s).fiber j)
    (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)).X j ≪≫
      powerSlotSpectrumCotensorIso X r ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ))
    (maySingularPowerOperatorOfSimplex X θ [n + 1] g)
    (congrArg (fun n ↦ asCofSpectrum
          (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n)))
          (mayOperatorBarFaceGrade_singleBlock X θ s j i (n + 1) hl hk)) h
  exact h'

/-! ### Chains of the subdivision category -/

private theorem groth_eqToHom_fiber {B : Type*} [Category B] {F : B ⥤ Cat}
    {a b c : Grothendieck F} (e : a ⟶ b) (h : b = c) :
    HEq (Arrow.mk ((e ≫ eqToHom h : a ⟶ c).fiber)) (Arrow.mk e.fiber) := by
  subst c
  have h1 : e ≫ eqToHom rfl = e := by simp
  rw [h1]

private theorem groth_eqToHom_base' {B : Type*} [Category B] {F : B ⥤ Cat}
    {a b c : Grothendieck F} (e : a ⟶ b) (h : b = c) :
    Arrow.mk ((e ≫ eqToHom h : a ⟶ c).base) = Arrow.mk e.base := by
  subst c
  simp

/-- The fibre of the Grothendieck arrow of an arrow of the subdivision category is the fibre of
the Grothendieck arrow of its simplicial operator. -/
theorem mayOperatorBarGrothArrow_fiber_heq_at {s t : simplexCategoryOf (mayOperatorBar X)} (φ : s ⟶ t) :
    HEq (Arrow.mk (mayOperatorBarGrothArrow X φ).fiber)
      (Arrow.mk (mayOperatorBarGrothArrowAt X (r := t.objDown.1.unop.len) (q := s.objDown.1.unop.len)
        φ.down.hom.unop s.objDown.2).fiber) := by
  unfold mayOperatorBarGrothArrow
  exact groth_eqToHom_fiber _ _

theorem mayOperatorBarGrothArrow_base_arrow_at {s t : simplexCategoryOf (mayOperatorBar X)} (φ : s ⟶ t) :
    Arrow.mk (mayOperatorBarGrothArrow X φ).base =
      Arrow.mk (mayOperatorBarSkip X (q := s.objDown.1.unop.len) s.objDown.2
        ((SimplexCategory.Hom.toOrderHom (a := ⦋t.objDown.1.unop.len⦌)
          (b := ⦋s.objDown.1.unop.len⦌) φ.down.hom.unop) 0)) := by
  unfold mayOperatorBarGrothArrow
  exact groth_eqToHom_base' _ _

private theorem arrow_mk_of_eqToHom {B : Type*} [Category B] {x y b : B} (p : x = b) (q : b = y)
    (g : x ⟶ y) (hg : g = eqToHom p ≫ 𝟙 b ≫ eqToHom q) : Arrow.mk g = Arrow.mk (𝟙 b) := by
  subst p
  subst q
  subst hg
  simp

theorem map_arrow_of_const {D B : Type 1} [SmallCategory D] [SmallCategory B]
    (T : D ⥤ B) {n : ℕ} (c : ComposableArrows D n) (b : B)
    (hb : c ⋙ T = (Functor.const _).obj b) {i j : Fin (n + 1)} (f : i ⟶ j) :
    Arrow.mk (T.map (c.map f)) = Arrow.mk (𝟙 b) :=
  arrow_mk_of_eqToHom _ _ _ (Functor.congr_hom hb f)

/-- **The tag maps of a constant-tag chain are identities of `pt 1`.** -/
theorem mayOperatorBarSkip_of_constantTag {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    Arrow.mk (mayOperatorBarSkip X (q := (c.obj i).objDown.1.unop.len) (c.obj i).objDown.2
        ((SimplexCategory.Hom.toOrderHom (a := ⦋(c.obj j).objDown.1.unop.len⦌)
          (b := ⦋(c.obj i).objDown.1.unop.len⦌) (c.map f).down.hom.unop) 0)) =
      Arrow.mk (𝟙 (CoCart.pt.{1} 1)) :=
  (mayOperatorBarGrothArrow_base_arrow_at X (c.map f)).symm.trans
    ((mayOperatorBarGrothArrow_base X (c.map f)).trans
      (map_arrow_of_const (firstTag (mayOperatorBarTag X)) c _ hb f))

/-- Edges of the fibre chain of a constant-tag chain: the fibres of the Grothendieck arrows of
the simplicial operators of the chain. -/
theorem nativeMayFibreChain_map_arrow_at (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    HEq (Arrow.mk ((nativeMayFibreChain X h c hb).map f))
      (Arrow.mk (mayOperatorBarGrothArrowAt X (r := (c.obj j).objDown.1.unop.len)
        (q := (c.obj i).objDown.1.unop.len) (c.map f).down.hom.unop (c.obj i).objDown.2).fiber) :=
  (nativeMayFibreChain_map_arrow X h c hb f).trans (mayOperatorBarGrothArrow_fiber_heq_at X (c.map f))

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
theorem fib1_component_heq {b : CoCart.FinS.{1}} (e : b = CoCart.pt.{1} 1)
    (a : Arrow ((pushCat.{0, 1} CofSp).obj b))
    (a' : Arrow ((pushCat.{0, 1} CofSp).obj (CoCart.pt.{1} 1))) (h : HEq a' a)
    (k : Fin (ULift.down b).n) :
    HEq (Arrow.mk ((fib1 (C := CofSp)).map a'.hom)) (Arrow.mk (a.hom k)) := by
  subst e
  cases eq_of_heq h
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-! ### Unary tag, chart-free, and the chain corollary -/

/-- The grade of the face `θ^* s` when the tag map is the identity of `pt 1`. -/
theorem mayOperatorBarFaceGrade_unary {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (hd : Arrow.mk (mayOperatorBarSkip X s (θ.toOrderHom 0)) = Arrow.mk (𝟙 (CoCart.pt.{1} 1)))
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) (k : ℕ)
    (hk : ∀ i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n,
      (mayOperatorBarGrade X s).1 i.succ = k) :
    k = (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ := by
  obtain ⟨i, hl⟩ := fibL_of_arrow_id (mayOperatorBarSkip X s (θ.toOrderHom 0)) hd j
  exact mayOperatorBarFaceGrade_singleBlock X θ s j i k hl (hk i)

/-- **Unary tag, positive rank, chart-free.** -/
theorem mayOperatorBarGrothArrowAt_fiber_unary_arrow {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (hd : Arrow.mk (mayOperatorBarSkip X s (θ.toOrderHom 0)) = Arrow.mk (𝟙 (CoCart.pt.{1} 1)))
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) (n : ℕ)
    (hk : ∀ i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n,
      (mayOperatorBarGrade X s).1 i.succ = n + 1)
    (g : C(simplexParameter q, SM X (n + 1)))
    (hg : HEq g (mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j)) :
    Arrow.mk ((mayOperatorBarGrothArrowAt X θ s).fiber j) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X θ [n + 1] g ≫
        eqToHom (congrArg (fun n ↦ asCofSpectrum
          (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n)))
          (mayOperatorBarFaceGrade_unary X θ s hd j (n + 1) hk)) ≫
        (powerSlotSpectrumCotensorIso X r
          ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ)).inv ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)).X j).inv) := by
  obtain ⟨i, hl⟩ := fibL_of_arrow_id (mayOperatorBarSkip X s (θ.toOrderHom 0)) hd j
  exact mayOperatorBarGrothArrowAt_fiber_singleBlock_arrow X θ s j i n hl (hk i) g hg

/-- The bar simplex at the `i`-th vertex of a chain of the subdivision category. -/
abbrev nativeMayChainSimplex {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n) (i : Fin (n + 1)) :
    (mayOperatorBar X) _⦋(c.obj i).objDown.1.unop.len⦌ :=
  (c.obj i).objDown.2

/-- The simplicial operator of the edge `i ⟶ j` of a chain of the subdivision category. -/
abbrev nativeMayChainOperator {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n) {i j : Fin (n + 1)} (f : i ⟶ j) :
    ⦋(c.obj j).objDown.1.unop.len⦌ ⟶ ⦋(c.obj i).objDown.1.unop.len⦌ :=
  (c.map f).down.hom.unop

/-- **Edges of the fibre chain, componentwise.** For a constant-tag chain `c`, the image under
`fib1` of the edge `i ⟶ j` of its fibre chain is (as an arrow) the component of the fibre of the
Grothendieck arrow of the operator of the edge at the simplex `c_i`. -/
theorem nativeMayFibreChain_map_component (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j)
    (k : Fin (ULift.down (mayOperatorBarTagAt X (nativeMayChainSimplex X c i)
      ((nativeMayChainOperator X c f).toOrderHom 0))).n) :
    HEq (Arrow.mk ((fib1 (C := CofSp)).map ((nativeMayFibreChain X h c hb).map f)))
      (Arrow.mk ((mayOperatorBarGrothArrowAt X (nativeMayChainOperator X c f)
        (nativeMayChainSimplex X c i)).fiber k)) :=
  fib1_component_heq (congrArg Arrow.right (mayOperatorBarSkip_of_constantTag X c hb f))
    (Arrow.mk (mayOperatorBarGrothArrowAt X (nativeMayChainOperator X c f)
        (nativeMayChainSimplex X c i)).fiber)
    (Arrow.mk ((nativeMayFibreChain X h c hb).map f))
    (nativeMayFibreChain_map_arrow_at X h c hb f) k

/-- **Edges of the fibre chain as power operators, positive rank.** If the grade of `c_i` is
`n + 1`, the image under `fib1` of the edge `i ⟶ j` of the fibre chain is (as an arrow) the
power operator of `[n + 1]` and the label family of `c_i`, followed by the inverse target chart. -/
theorem nativeMayFibreChain_map_unaryOperator (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j)
    (k : Fin (ULift.down (mayOperatorBarTagAt X (nativeMayChainSimplex X c i)
      ((nativeMayChainOperator X c f).toOrderHom 0))).n) (m : ℕ)
    (hk : ∀ l : Fin (ULift.down (mayOperatorBarFirstTag X (nativeMayChainSimplex X c i))).n,
      (mayOperatorBarGrade X (nativeMayChainSimplex X c i)).1 l.succ = m + 1)
    (g : C(simplexParameter (c.obj i).objDown.1.unop.len, SM X (m + 1)))
    (hg : HEq g (mayOperatorBarFiberLabel X (nativeMayChainSimplex X c i)
      ((nativeMayChainOperator X c f).toOrderHom 0) k)) :
    HEq (Arrow.mk ((fib1 (C := CofSp)).map ((nativeMayFibreChain X h c hb).map f)))
      (Arrow.mk (maySingularPowerOperatorOfSimplex X (nativeMayChainOperator X c f) [m + 1] g ≫
        eqToHom (congrArg (fun n ↦ asCofSpectrum
          (ptCotensor (Δ[(c.obj j).objDown.1.unop.len] : SSet.{0})
            (maySingularPower (smallPointed X) n)))
          (mayOperatorBarFaceGrade_unary X (nativeMayChainOperator X c f)
            (nativeMayChainSimplex X c i) (mayOperatorBarSkip_of_constantTag X c hb f) k (m + 1) hk)) ≫
        (powerSlotSpectrumCotensorIso X (c.obj j).objDown.1.unop.len
          ((mayOperatorBarGrade X ((mayOperatorBar X).map (nativeMayChainOperator X c f).op
            (nativeMayChainSimplex X c i))).1 k.succ)).inv ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map (nativeMayChainOperator X c f).op
            (nativeMayChainSimplex X c i))).X k).inv)) :=
  (nativeMayFibreChain_map_component X h c hb f k).trans
    (heq_of_eq (mayOperatorBarGrothArrowAt_fiber_unary_arrow X (nativeMayChainOperator X c f)
      (nativeMayChainSimplex X c i) (mayOperatorBarSkip_of_constantTag X c hb f) k m hk g hg))

end StableAdams.EvenPicardSpectrum.MayRectification
