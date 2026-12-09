module

public import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
public import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionGammaSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.VectorBundle.Tautological.InfiniteDirectSum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local sections of the infinite principal bundle `q∞ : F∞(n) → G∞(n)`

For a finite frame `V₀ : Frame n N₀` (padded to `W : ℕ → Fin n → ℂ`) and an infinite projection `P`, the
**stage-independent Gram matrix** `gsGram V₀ P = Wᴴ P W` (finite range sums, `n × n`) decides the chart
`gsChart V₀ = {P | det (Wᴴ P W) ≠ 0}`, open in `G∞(n)` (`isOpen_gsChart`), containing `q∞ V₀` and covering `G∞(n)`
(`exists_gsChart`). On it the section is
`gsSec P = P W (CFC.sqrt (Wᴴ P W))⁻¹`
(the selected positive square root; no eigenbasis choice). It is a frame (`gsSecMat_mem`), lies over `P`
(`qInf_gsSec`: the rank/trace argument `P W G⁻¹ Wᴴ P = P`), and is continuous on the chart
(`continuous_gsSec`, via the stagewise test `Union.continuousOn_of_stg` for the final topology).
All ranks `n` (including `0`) and stages are allowed; inverses occur only at units.
-/

noncomputable section

open Matrix Topology Set Function
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

universe u

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Continuity on open sets of a union -/

theorem Union.continuousOn_of_stg {Z : Type u} {X : ℕ → Type u} [∀ N, TopologicalSpace (X N)] (pad : ∀ N, X N → Z)
    {Y : Type*} [TopologicalSpace Y] {f : Union.Un (X := X) pad → Y} {U : Set (Union.Un (X := X) pad)}
    (hU : IsOpen U) (h : ∀ N, ContinuousOn (f ∘ Union.stg pad N) (Union.stg pad N ⁻¹' U)) : ContinuousOn f U := by
  rw [continuousOn_iff']
  intro t ht
  refine ⟨f ⁻¹' t ∩ U, ?_, by rw [inter_assoc, inter_self]⟩
  rw [Union.isOpen_Un_iff]
  intro N
  have hN := (h N).isOpen_inter_preimage ((Union.isOpen_Un_iff pad).1 hU N) ht
  rw [preimage_inter]
  convert hN using 1
  rw [inter_comm]; rfl

/-! ### Finite sums with supports -/

theorem sum_fin_eq_range {M L : ℕ} (f : ℕ → ℂ) (hf : ∀ i, M ≤ i ∨ L ≤ i → f i = 0) :
    ∑ i : Fin M, f i = ∑ i ∈ Finset.range L, f i := by
  rw [Fin.sum_univ_eq_sum_range f M]
  have h1 := Finset.sum_subset (Finset.range_mono (le_max_left M L)) (fun i _ hi => hf i
    (Or.inl (by simpa using hi)))
  have h2 := Finset.sum_subset (Finset.range_mono (le_max_right M L)) (fun i _ hi => hf i
    (Or.inr (by simpa using hi)))
  rw [h1, h2]

variable {n N₀ : ℕ} (V₀ : Frame n N₀)

/-- The padded reference frame. -/
abbrev gsW : ℕ → Fin n → ℂ := padF n N₀ V₀

/-- **The stage-independent Gram matrix** `Wᴴ A W`. -/
def gsGram (A : ℕ → ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun a b =>
  ∑ i ∈ Finset.range N₀, ∑ j ∈ Finset.range N₀, star (gsW V₀ i a) * A i j * gsW V₀ j b

theorem continuous_gsGram : Continuous (gsGram V₀) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop

/-- The reference frame at stage `M`. -/
def gsWM (M : ℕ) : Matrix (Fin M) (Fin n) ℂ := toMat M (gsW V₀)

theorem gsW_zero {i : ℕ} (h : N₀ ≤ i) (a : Fin n) : gsW V₀ i a = 0 := supp_padF V₀ i h a

theorem gsGram_padM {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    gsGram V₀ (padM A) = (gsWM V₀ M)ᴴ * A * gsWM V₀ M := by
  ext a b
  simp only [gsGram, Matrix.mul_apply, conjTranspose_apply, gsWM, toMat, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (sum_fin_eq_range (M := M) (L := N₀) (fun j => ∑ i ∈ Finset.range N₀,
      star (gsW V₀ i a) * padM A i j * gsW V₀ j b) ?_).symm.trans ?_
  · intro j hj
    rcases hj with hj | hj
    · exact Finset.sum_eq_zero fun i _ => by simp [padM, not_lt.2 hj]
    · exact Finset.sum_eq_zero fun i _ => by rw [gsW_zero V₀ hj, mul_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine (sum_fin_eq_range (M := M) (L := N₀) (fun i => star (gsW V₀ i a) * padM A i j * gsW V₀ j b) ?_).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    · intro i hi
      rcases hi with hi | hi
      · simp [padM, not_lt.2 hi]
      · rw [gsW_zero V₀ hi, star_zero, zero_mul, zero_mul]
    · simp [padM, i.2, j.2]

/-! ### The chart -/

/-- **The chart** around `q∞ V₀`. -/
def gsChart : Set (Ginf n) := {P | IsUnit (gsGram V₀ P.1).det}

theorem continuous_ginfVal : Continuous (fun P : Ginf n => P.1) :=
  Union.continuous_of_stg _ fun N => continuous_padG n N

theorem isOpen_gsChart : IsOpen (gsChart V₀) := by
  have : gsChart V₀ = (fun P : Ginf n => (gsGram V₀ P.1).det) ⁻¹' {z | z ≠ 0} := by
    ext P; exact isUnit_iff_ne_zero
  rw [this]
  exact isOpen_ne.preimage (((continuous_gsGram V₀).comp continuous_ginfVal).matrix_det)

theorem gsWM_N₀ : gsWM V₀ N₀ = V₀.1 := toMat_padF V₀

theorem gsGram_self : gsGram V₀ (qInf (stgF n N₀ V₀)).1 = 1 := by
  rw [qInf_stg]
  change gsGram V₀ (padM (qMat V₀.1)) = 1
  rw [gsGram_padM, gsWM_N₀]
  change V₀.1ᴴ * (V₀.1 * V₀.1ᴴ) * V₀.1 = 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, V₀.2, Matrix.mul_one, V₀.2]

theorem mem_gsChart_self : qInf (stgF n N₀ V₀) ∈ gsChart V₀ := by
  change IsUnit (gsGram V₀ _).det
  rw [gsGram_self, det_one]; exact isUnit_one

/-- **The charts cover `G∞(n)`.** -/
theorem exists_gsChart (P : Ginf n) : ∃ (N₀ : ℕ) (V₀ : Frame n N₀), P ∈ gsChart V₀ := by
  obtain ⟨V, rfl⟩ := qInf_surjective P
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  exact ⟨N, W, mem_gsChart_self W⟩

/-! ### The stage section -/

section Stage

variable {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)

/-- `B = A W`. -/
def gsB : Matrix (Fin M) (Fin n) ℂ := A * gsWM V₀ M

theorem gsB_gram (hA : IsStarProjection A) : (gsB V₀ A)ᴴ * gsB V₀ A = (gsWM V₀ M)ᴴ * A * gsWM V₀ M := by
  have hps : Aᴴ = A := by rw [← star_eq_conjTranspose]; exact hA.isSelfAdjoint.star_eq
  rw [gsB, conjTranspose_mul, hps, Matrix.mul_assoc, ← Matrix.mul_assoc A A, hA.isIdempotentElem.eq,
    Matrix.mul_assoc]

/-- The positive square root of the Gram matrix. -/
def gsS : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt ((gsB V₀ A)ᴴ * gsB V₀ A)

theorem gsS_sq : gsS V₀ A * gsS V₀ A = (gsB V₀ A)ᴴ * gsB V₀ A := by
  have hG : 0 ≤ (gsB V₀ A)ᴴ * gsB V₀ A := (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  show CFC.sqrt ((gsB V₀ A)ᴴ * gsB V₀ A) * CFC.sqrt ((gsB V₀ A)ᴴ * gsB V₀ A) = _
  simpa only [pow_two] using CFC.sq_sqrt ((gsB V₀ A)ᴴ * gsB V₀ A) hG

theorem gsS_herm : (gsS V₀ A)ᴴ = gsS V₀ A :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg ((gsB V₀ A)ᴴ * gsB V₀ A))).isHermitian.eq

theorem gsS_isUnit (hA : IsStarProjection A) (hu : IsUnit ((gsWM V₀ M)ᴴ * A * gsWM V₀ M).det) :
    IsUnit (gsS V₀ A).det := by
  rw [← gsB_gram V₀ A hA] at hu
  have hG : ((gsB V₀ A)ᴴ * gsB V₀ A).PosDef := by
    refine Matrix.PosDef.conjTranspose_mul_self _ ?_
    intro x y hxy
    have hinj := (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hu))
    apply hinj
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  exact (Matrix.isUnit_iff_isUnit_det _).1
    ((CFC.isUnit_sqrt_iff ((gsB V₀ A)ᴴ * gsB V₀ A) hG.posSemidef.nonneg).2 hG.isUnit)

/-- **The stage section matrix** `A W (√G)⁻¹`. -/
def gsSecMat : Matrix (Fin M) (Fin n) ℂ := gsB V₀ A * (gsS V₀ A)⁻¹

theorem gsSecMat_mem (hA : IsStarProjection A) (hu : IsUnit ((gsWM V₀ M)ᴴ * A * gsWM V₀ M).det) :
    gsSecMat V₀ A ∈ Frame n M := by
  have hS := gsS_isUnit V₀ A hA hu
  change (gsB V₀ A * (gsS V₀ A)⁻¹)ᴴ * (gsB V₀ A * (gsS V₀ A)⁻¹) = 1
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, gsS_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (gsB V₀ A)ᴴ,
    ← gsS_sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.one_mul,
    mul_nonsing_inv _ hS]

/-- **The section lies over `A`**: `q (A W (√G)⁻¹) = A`. -/
theorem gsSecMat_q (hA : A ∈ Grass n M) (hu : IsUnit ((gsWM V₀ M)ᴴ * A * gsWM V₀ M).det) :
    gsSecMat V₀ A * (gsSecMat V₀ A)ᴴ = A := by
  have hP := hA.1
  have hps : Aᴴ = A := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  set B := gsB V₀ A
  set S := gsS V₀ A
  have hS := gsS_isUnit V₀ A hP hu
  set Q := gsSecMat V₀ A * (gsSecMat V₀ A)ᴴ with hQdef
  have hF := gsSecMat_mem V₀ A hP hu
  -- `Q` is a star projection of rank `n`
  have hQproj : IsStarProjection Q := qMat_isStarProjection hF
  have hQrank : Q.rank = n := (qMat_mem hF).2
  -- `A Q = Q` and `Q A = Q`
  have hAB : A * B = B := by
    change A * (A * gsWM V₀ M) = A * gsWM V₀ M
    rw [← Matrix.mul_assoc, hP.isIdempotentElem.eq]
  have hAQ : A * Q = Q := by
    rw [hQdef, gsSecMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB]
  have hQA : Q * A = Q := by
    have := congrArg conjTranspose hAQ
    rwa [conjTranspose_mul, hps, show Qᴴ = Q from hQproj.isSelfAdjoint.star_eq] at this
  -- `A - Q` is a star projection of trace zero
  have hE : IsIdempotentElem (A - Q) := by
    change (A - Q) * (A - Q) = A - Q
    rw [sub_mul, mul_sub, mul_sub, hP.isIdempotentElem.eq, hAQ, hQA, hQproj.isIdempotentElem.eq]
    abel
  have htr : (A - Q).trace = 0 := by
    rw [trace_sub, ← rank_eq_trace hP.isIdempotentElem, ← rank_eq_trace hQproj.isIdempotentElem, hA.2, hQrank,
      sub_self]
  have hEs : (A - Q)ᴴ = A - Q := by
    rw [conjTranspose_sub, hps, show Qᴴ = Q from hQproj.isSelfAdjoint.star_eq]
  have h2 : ((A - Q)ᴴ * (A - Q)).trace = 0 := by rw [hEs, hE.eq, htr]
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h2
  exact (sub_eq_zero.1 h2).symm

end Stage

/-! ### Continuity of the inverse square root -/

theorem continuous_sqrtInv {Y : Type*} [TopologicalSpace Y] {m : ℕ} (B : Y → Matrix (Fin m) (Fin n) ℂ)
    (hB : Continuous B) (hu : ∀ y, IsUnit (CFC.sqrt ((B y)ᴴ * B y)).det) :
    Continuous fun y => (CFC.sqrt ((B y)ᴴ * B y))⁻¹ := by
  have hG : Continuous fun y => (B y)ᴴ * B y := hB.matrix_conjTranspose.matrix_mul hB
  have hS : Continuous fun y => CFC.sqrt ((B y)ᴴ * B y) :=
    (CFC.continuousOn_sqrt (A := Matrix (Fin n) (Fin n) ℂ)).comp_continuous hG
      (fun y => (Matrix.posSemidef_conjTranspose_mul_self (B y)).nonneg)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hInvAt : ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℂ => A⁻¹) (CFC.sqrt ((B y)ᴴ * B y)) :=
    continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using (NormedField.continuousAt_inv.mpr (isUnit_iff_ne_zero.mp (hu y))))
  exact ContinuousAt.comp' (f := fun y => CFC.sqrt ((B y)ᴴ * B y)) (g := fun A : Matrix (Fin n) (Fin n) ℂ => A⁻¹)
    hInvAt hS.continuousAt

/-! ### The infinite section -/

theorem padG_eq_padM {M : ℕ} (P : Grass n M) : padG n M P = padM P.1 := rfl

theorem stgG_mem_gsChart {M : ℕ} (P : Grass n M) :
    stgG n M P ∈ gsChart V₀ ↔ IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det := by
  change IsUnit (gsGram V₀ (padM P.1)).det ↔ _
  rw [gsGram_padM]

/-- The stage section as a frame. -/
def gsSecStage {M : ℕ} (P : Grass n M) (h : IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det) : Frame n M :=
  ⟨gsSecMat V₀ P.1, gsSecMat_mem V₀ P.1 P.2.1 h⟩

theorem q_gsSecStage {M : ℕ} (P : Grass n M) (h : IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det) :
    q (gsSecStage V₀ P h) = P := Subtype.ext (gsSecMat_q V₀ P.1 P.2 h)

/-- **The stage-independent section formula** `P W (√(Wᴴ P W))⁻¹`. -/
def gsSecFun (A : ℕ → ℕ → ℂ) : ℕ → Fin n → ℂ := fun i a =>
  ∑ b, (∑ j ∈ Finset.range N₀, A i j * gsW V₀ j b) * (CFC.sqrt (gsGram V₀ A))⁻¹ b a

theorem padF_gsSecStage {M : ℕ} (P : Grass n M) (h : IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det) :
    padF n M (gsSecStage V₀ P h) = gsSecFun V₀ (padM P.1) := by
  have hS : CFC.sqrt (gsGram V₀ (padM P.1)) = gsS V₀ P.1 := by
    rw [gsGram_padM, ← gsB_gram V₀ P.1 P.2.1]; rfl
  funext i a
  by_cases hi : i < M
  · simp only [padF, hi, ↓reduceDIte, gsSecFun, hS]
    change (gsB V₀ P.1 * (gsS V₀ P.1)⁻¹) ⟨i, hi⟩ a = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [gsB, Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (sum_fin_eq_range (M := M) (L := N₀) (fun j => padM P.1 i j * gsW V₀ j b) ?_)
    · simp [padM, hi, j.2, gsWM, toMat]
    · intro j hj
      rcases hj with hj | hj
      · simp [padM, not_lt.2 hj]
      · rw [gsW_zero V₀ hj, mul_zero]
  · simp only [padF, hi, ↓reduceDIte, gsSecFun]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_eq_zero fun j _ => by simp [padM, hi], zero_mul]

/-- **The infinite local section** over the chart. -/
def gsSec (P : gsChart V₀) : Finf n :=
  ⟨gsSecFun V₀ P.1.1, by
    obtain ⟨M, P', h⟩ := Union.exists_stg _ P.1
    have hm := (stgG_mem_gsChart V₀ P').1 (by rw [show stgG n M P' = P.1 from h]; exact P.2)
    exact ⟨M, gsSecStage V₀ P' hm, by rw [padF_gsSecStage, ← h]; rfl⟩⟩

theorem gsSec_stg {M : ℕ} (P : Grass n M) (hP : stgG n M P ∈ gsChart V₀) :
    gsSec V₀ ⟨stgG n M P, hP⟩ = stgF n M (gsSecStage V₀ P ((stgG_mem_gsChart V₀ P).1 hP)) :=
  Subtype.ext (padF_gsSecStage V₀ P _).symm

/-- **The section lies over the identity**: `q∞ ∘ gsSec = id`. -/
theorem qInf_gsSec (P : gsChart V₀) : qInf (gsSec V₀ P) = P.1 := by
  obtain ⟨P₁, hP₁⟩ := P
  obtain ⟨M, P', rfl⟩ := Union.exists_stg _ P₁
  rw [gsSec_stg V₀ P' hP₁, qInf_stg, q_gsSecStage]

theorem continuous_gsSecStage (M : ℕ) :
    Continuous fun P : {P : Grass n M // IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det} =>
      gsSecStage V₀ P.1 P.2 := by
  have hB : Continuous fun P : {P : Grass n M // IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det} =>
      gsB V₀ P.1.1 := (continuous_subtype_val.comp continuous_subtype_val).matrix_mul continuous_const
  have hu : ∀ P : {P : Grass n M // IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det},
      IsUnit (CFC.sqrt ((gsB V₀ P.1.1)ᴴ * gsB V₀ P.1.1)).det := fun P => gsS_isUnit V₀ P.1.1 P.1.2.1 P.2
  have hinv := continuous_sqrtInv (fun P : {P : Grass n M // IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det} =>
    gsB V₀ P.1.1) hB hu
  have hmat := hB.matrix_mul hinv
  exact hmat.subtype_mk (fun P => gsSecMat_mem V₀ P.1.1 P.1.2.1 P.2)

open Classical in
/-- The section extended by a constant outside the chart. -/
def gsSecTot (P : Ginf n) : Finf n := if h : P ∈ gsChart V₀ then gsSec V₀ ⟨P, h⟩ else stgF n N₀ V₀

theorem gsSecTot_eq (P : gsChart V₀) : gsSecTot V₀ P.1 = gsSec V₀ P := by
  classical
  exact dite_eq_left P.2

/-- **The section is continuous on the chart.** -/
theorem continuousOn_gsSecTot : ContinuousOn (gsSecTot V₀) (gsChart V₀) := by
  refine Union.continuousOn_of_stg _ (isOpen_gsChart V₀) fun M => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((Union.continuous_stg _ M).comp ((continuous_gsSecStage V₀ M).comp
    (Continuous.subtype_mk continuous_subtype_val
      (fun P : ↥(stgG n M ⁻¹' gsChart V₀) => (stgG_mem_gsChart V₀ P.1).1 P.2)))).congr ?_
  intro P
  show stgF n M (gsSecStage V₀ P.1 ((stgG_mem_gsChart V₀ P.1).1 P.2)) = gsSecTot V₀ (stgG n M P.1)
  rw [gsSecTot_eq V₀ ⟨stgG n M P.1, P.2⟩]
  exact (gsSec_stg V₀ P.1 P.2).symm

/-- **The infinite local section is continuous.** -/
theorem continuous_gsSec : Continuous (gsSec V₀) := by
  have := (continuousOn_iff_continuous_domRestrict.1 (continuousOn_gsSecTot V₀))
  exact this.congr fun P => gsSecTot_eq V₀ P

end StableAdams.ConnectiveComplexKTheory.KGeom
