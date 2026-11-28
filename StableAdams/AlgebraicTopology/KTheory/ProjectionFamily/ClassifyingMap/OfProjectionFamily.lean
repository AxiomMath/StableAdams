module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.ToProjectionFamily
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.InjectiveReindex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projection families as classifying maps; Murray–von Neumann equivalent families are homotopic

The inverse half of the geometric comparison:

* `msOf : Proj N → MS`, `A ↦ ⟨rank A, A⟩`, **continuous** (`continuous_msOf`: the rank is locally constant since it
  equals the trace, `trace_proj`, `isOpen_rank`);
* **`clsOf p : C(X, MS)`** for a projection family `p : ProjectionFamily X (Fin N)` (no compactness needed);
  **`famOf_clsOf`**, **`clsOf_famOf`**: `clsOf` and `famOf` are inverse at a good stage;
* `rotM c s P Q V`, the block matrix `[[c²P, cs Vᴴ], [cs V, s²Q]]`; for a partial isometry (`Vᴴ V = P`, `V Vᴴ = Q`,
  whence `V P = V`, `pi_right`) and `c² + s² = 1` it is a star projection of the rank of `P` (`rotM_proj`,
  `rank_rotM`);
* **`clsOf_homotopic_of_iso`**: a `ProjectionIso p q` (a continuous family of partial isometries, any two ambient
  sizes) gives homotopic classifying maps, through the rotation `c = cos(πt/2)`, `s = sin(πt/2)` from `p ⊕ 0` to
  `0 ⊕ q` and the coordinate shift (`homotopic_of_inj`); hence **`vectS_eq_of_iso`**: `⟦clsOf p⟧ = ⟦clsOf q⟧`.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap

/-! ### Projections of a fixed size -/

/-- The star projections of size `N`. -/
abbrev Proj (N : ℕ) := {A : Matrix (Fin N) (Fin N) ℂ // IsStarProjection A}

/-- The point of `MS` of a projection. -/
def msOf {N : ℕ} (A : Proj N) : MS := ⟨A.1.rank, stgG A.1.rank N ⟨A.1, A.2, rfl⟩⟩

theorem msOf_congr {N : ℕ} {A B : Proj N} (h : A.1 = B.1) : msOf A = msOf B := by
  rw [Subtype.ext h]

theorem trace_proj {N : ℕ} (A : Proj N) : A.1.trace = A.1.rank := (rank_eq_trace A.2.isIdempotentElem).symm

theorem rank_eq_of_trace {N : ℕ} (A : Proj N) {r : ℕ} (h : ‖A.1.trace - r‖ < 1 / 2) : A.1.rank = r := by
  by_contra hne
  have hd : ((A.1.rank : ℤ) - r) ≠ 0 := by omega
  rw [trace_proj, show ((A.1.rank : ℂ) - r) = (((A.1.rank : ℤ) - r : ℤ) : ℂ) by push_cast; ring,
    Complex.norm_intCast] at h
  have h1 : (1 : ℝ) ≤ |(((A.1.rank : ℤ) - r : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  linarith

theorem isOpen_rank (N r : ℕ) : IsOpen {A : Proj N | A.1.rank = r} := by
  have e : {A : Proj N | A.1.rank = r} = {A : Proj N | ‖A.1.trace - r‖ < 1 / 2} := by
    ext A
    constructor
    · intro h
      change ‖A.1.trace - r‖ < 1 / 2
      rw [trace_proj, show A.1.rank = r from h, sub_self, norm_zero]; norm_num
    · exact rank_eq_of_trace A
  rw [e]
  exact isOpen_lt ((continuous_subtype_val.matrix_trace.sub continuous_const).norm) continuous_const

theorem continuous_msOf (N : ℕ) : Continuous (msOf (N := N)) := by
  rw [continuous_iff_continuousAt]
  intro A₀
  let r := A₀.1.rank
  let U : Set (Proj N) := {A | A.1.rank = r}
  have hU : IsOpen U := isOpen_rank N r
  have hc : ContinuousOn msOf U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : U → MS := fun A => ⟨r, stgG r N ⟨A.1.1, A.1.2, A.2⟩⟩
    have hg : Continuous g := continuous_sigmaMk.comp
      ((Union.continuous_stg (X := fun N => ↥(Grass r N)) (padG r) N).comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
    exact hg.congr fun A => sig_val_eq A.2.symm rfl
  exact hc.continuousAt (hU.mem_nhds rfl)

/-! ### The classifying map of a projection family -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The classifying map of a projection family.** -/
def clsOf {N : ℕ} (p : ProjectionFamily X (Fin N)) : C(X, MS) :=
  ⟨fun x => msOf ⟨p x, p.isStarProjection x⟩, (continuous_msOf N).comp (p.continuous.subtype_mk _)⟩

theorem clsOf_apply {N : ℕ} (p : ProjectionFamily X (Fin N)) (x : X) :
    clsOf p x = msOf ⟨p x, p.isStarProjection x⟩ := rfl

theorem good_clsOf {N : ℕ} (p : ProjectionFamily X (Fin N)) : Good (clsOf p) N :=
  fun x _ hn => ⟨⟨p x, p.isStarProjection x, hn⟩, rfl⟩

/-- **`famOf ∘ clsOf = id`.** -/
theorem famOf_clsOf {N : ℕ} (p : ProjectionFamily X (Fin N)) : famOf (clsOf p) N (good_clsOf p) = p :=
  ProjectionFamily.ext fun x => Matrix.ext fun i j =>
    padG_fin (n := (p x).rank) ⟨p x, p.isStarProjection x, rfl⟩ i j

theorem padG_congr {n m N : ℕ} (P : Grass n N) (Q : Grass m N) (h : P.1 = Q.1) : padG n N P = padG m N Q := by
  funext i j; unfold padG; rw [h]

/-- **`clsOf ∘ famOf = id`** at a good stage. -/
theorem clsOf_famOf (f : C(X, MS)) (N : ℕ) (h : Good f N) : clsOf (famOf f N h) = f :=
  ContinuousMap.ext fun x => by
    obtain ⟨Q, hQ⟩ := h x _ rfl
    have hm : matF f N x = Q.1 := matF_eq hQ
    have hr : (matF f N x).rank = (f x).1 := by rw [hm]; exact Q.2.2
    change msOf ⟨matF f N x, _⟩ = f x
    conv_rhs => rw [← Sigma.eta (f x)]
    exact sig_val_eq hr ((padG_congr _ Q hm).trans hQ.symm)

/-! ### The rotation -/

variable {N M : ℕ}

/-- The rotation block matrix. -/
def rotB (c s : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ :=
  fromBlocks ((c * c) • P) ((c * s) • Vᴴ) ((c * s) • V) ((s * s) • Q)

/-- The rotation on `Fin (N + M)`. -/
def rotM (c s : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin (N + M)) (Fin (N + M)) ℂ :=
  (rotB c s P Q V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

section PartialIsometry

variable {P : Matrix (Fin N) (Fin N) ℂ} {Q : Matrix (Fin M) (Fin M) ℂ} {V : Matrix (Fin M) (Fin N) ℂ}

theorem pi_right (hP : IsStarProjection P) (h1 : Vᴴ * V = P) : V * P = V := by
  have hPh : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hW : (V - V * P)ᴴ * (V - V * P) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, hPh]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [h1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc P Vᴴ V, h1, hPP,
      show P * Vᴴ * (V * P) = P * (Vᴴ * V) * P by simp only [Matrix.mul_assoc], h1, hPP, hPP]
    abel
  have := Matrix.conjTranspose_mul_self_eq_zero.1 hW
  exact (sub_eq_zero.1 this).symm

theorem pi_left (hP : IsStarProjection P) (h1 : Vᴴ * V = P) (h2 : V * Vᴴ = Q) : Q * V = V := by
  rw [← h2, Matrix.mul_assoc, h1, pi_right hP h1]

theorem pi_left' (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h1 : Vᴴ * V = P) (h2 : V * Vᴴ = Q) :
    Vᴴ * Q = Vᴴ := by
  have hQh : Qᴴ = Q := by rw [← star_eq_conjTranspose]; exact hQ.isSelfAdjoint.star_eq
  have := congrArg conjTranspose (pi_left hP h1 h2)
  rwa [conjTranspose_mul, hQh] at this

theorem pi_right' (hP : IsStarProjection P) (h1 : Vᴴ * V = P) : P * Vᴴ = Vᴴ := by
  have hPh : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  have := congrArg conjTranspose (pi_right hP h1)
  rwa [conjTranspose_mul, hPh] at this

theorem rotB_idem (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h1 : Vᴴ * V = P) (h2 : V * Vᴴ = Q)
    {c s : ℝ} (hcs : c * c + s * s = 1) : rotB c s P Q V * rotB c s P Q V = rotB c s P Q V := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  unfold rotB
  rw [fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, hQQ, h1, h2, pi_right hP h1, pi_left hP h1 h2,
    pi_left' hP hQ h1 h2, pi_right' hP h1, ← add_smul]
  congr 1 <;> congr 1
  · linear_combination (c * c) * hcs
  · linear_combination (c * s) * hcs
  · linear_combination (c * s) * hcs
  · linear_combination (s * s) * hcs

theorem rotB_herm (hP : IsStarProjection P) (hQ : IsStarProjection Q) (c s : ℝ) :
    (rotB c s P Q V)ᴴ = rotB c s P Q V := by
  have hPh : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  have hQh : Qᴴ = Q := by rw [← star_eq_conjTranspose]; exact hQ.isSelfAdjoint.star_eq
  unfold rotB
  rw [fromBlocks_conjTranspose]
  simp only [conjTranspose_smul, star_trivial, hPh, hQh, conjTranspose_conjTranspose]

theorem rotM_proj (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h1 : Vᴴ * V = P) (h2 : V * Vᴴ = Q)
    {c s : ℝ} (hcs : c * c + s * s = 1) : IsStarProjection (rotM c s P Q V) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · change rotM c s P Q V * rotM c s P Q V = rotM c s P Q V
    unfold rotM
    rw [submatrix_mul_equiv, rotB_idem hP hQ h1 h2 hcs]
  · rw [star_eq_conjTranspose]
    unfold rotM
    rw [conjTranspose_submatrix, rotB_herm hP hQ]

theorem trace_rotM (c s : ℝ) : (rotM c s P Q V).trace = (c * c : ℝ) • P.trace + (s * s : ℝ) • Q.trace := by
  have e : (rotM c s P Q V).trace = (rotB c s P Q V).trace := by
    simp only [trace, diag, rotM, submatrix_apply]
    exact Equiv.sum_comp finSumFinEquiv.symm (fun p => rotB c s P Q V p p)
  rw [e]
  simp only [trace, diag, rotB, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.smul_apply,
    Finset.smul_sum]

theorem rank_rotM (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h1 : Vᴴ * V = P) (h2 : V * Vᴴ = Q)
    {c s : ℝ} (hcs : c * c + s * s = 1) : (rotM c s P Q V).rank = P.rank := by
  have hq : Q.trace = P.trace := by rw [← h1, ← h2, trace_mul_comm]
  have h := rank_eq_trace (rotM_proj hP hQ h1 h2 hcs).isIdempotentElem
  rw [trace_rotM, hq, ← add_smul, hcs, one_smul, ← rank_eq_trace hP.isIdempotentElem] at h
  exact_mod_cast h

end PartialIsometry

/-! ### The ends of the rotation -/

theorem fse_lt {i : ℕ} (hi : i < N) (h : i < N + M) :
    finSumFinEquiv.symm (⟨i, h⟩ : Fin (N + M)) = Sum.inl ⟨i, hi⟩ := by
  rw [show (⟨i, h⟩ : Fin (N + M)) = Fin.castAdd M ⟨i, hi⟩ from rfl, finSumFinEquiv_symm_apply_castAdd]

theorem fse_ge {i : ℕ} (hi : N ≤ i) (h : i < N + M) :
    finSumFinEquiv.symm (⟨i, h⟩ : Fin (N + M)) = Sum.inr ⟨i - N, by omega⟩ := by
  rw [show (⟨i, h⟩ : Fin (N + M)) = Fin.natAdd N ⟨i - N, by omega⟩ from Fin.ext (by simp; omega),
    finSumFinEquiv_symm_apply_natAdd]

theorem rotM_zero (P : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin N) ℂ) :
    rotM 1 0 P Q V = (fromBlocks P 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp [rotM, rotB]

theorem rotM_one (P : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin N) ℂ) :
    rotM 0 1 P Q V = (fromBlocks 0 0 0 Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp [rotM, rotB]

/-- The padded entries of `P ⊕ 0`. -/
theorem padG_left {r : ℕ} (P : Grass r N) (PL : Grass r (N + M))
    (h : PL.1 = (fromBlocks P.1 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :
    padG r (N + M) PL = padG r N P := by
  funext i j
  unfold padG
  by_cases hi' : i < N + M
  · by_cases hj' : j < N + M
    · rw [dite_eq_left hi', dite_eq_left hj', h, submatrix_apply]
      by_cases hi : i < N
      · by_cases hj : j < N
        · rw [fse_lt hi, fse_lt hj, fromBlocks_apply₁₁, dite_eq_left hi, dite_eq_left hj]
        · rw [fse_lt hi, fse_ge (by omega) hj', fromBlocks_apply₁₂, Matrix.zero_apply, dite_eq_left hi, dite_eq_right hj]
      · rw [dite_eq_right hi]
        by_cases hj : j < N
        · rw [fse_ge (by omega) hi', fse_lt hj, fromBlocks_apply₂₁, Matrix.zero_apply]
        · rw [fse_ge (by omega) hi', fse_ge (by omega) hj', fromBlocks_apply₂₂, Matrix.zero_apply]
    · rw [dite_eq_left hi', dite_eq_right hj']
      by_cases hi : i < N
      · rw [dite_eq_left hi, dite_eq_right (by omega : ¬ j < N)]
      · rw [dite_eq_right hi]
  · rw [dite_eq_right hi', dite_eq_right (by omega : ¬ i < N)]

/-- The padded entries of `0 ⊕ Q` vanish on the first block. -/
theorem padG_right_zero {r : ℕ} (QR : Grass r (N + M)) {Q : Matrix (Fin M) (Fin M) ℂ}
    (h : QR.1 = (fromBlocks 0 0 0 Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) (I' J' : ℕ)
    (hIJ : I' < N ∨ J' < N) : padG r (N + M) QR I' J' = 0 := by
  unfold padG
  by_cases hI : I' < N + M
  · rw [dite_eq_left hI]
    by_cases hJ : J' < N + M
    · rw [dite_eq_left hJ, h, submatrix_apply]
      rcases hIJ with hI' | hJ'
      · rw [fse_lt hI']
        by_cases hJN : J' < N
        · rw [fse_lt hJN, fromBlocks_apply₁₁, Matrix.zero_apply]
        · rw [fse_ge (by omega) hJ, fromBlocks_apply₁₂, Matrix.zero_apply]
      · rw [fse_lt hJ']
        by_cases hIN : I' < N
        · rw [fse_lt hIN, fromBlocks_apply₁₁, Matrix.zero_apply]
        · rw [fse_ge (by omega) hI, fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [dite_eq_right hJ]
  · rw [dite_eq_right hI]

/-- The padded entries of `0 ⊕ Q` on the second block. -/
theorem padG_right_shift {r : ℕ} (QR : Grass r (N + M)) (Q : Grass r M)
    (h : QR.1 = (fromBlocks 0 0 0 Q.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) (a b : ℕ) :
    padG r (N + M) QR (a + N) (b + N) = padG r M Q a b := by
  unfold padG
  by_cases ha : a < M
  · by_cases hb : b < M
    · rw [dite_eq_left (by omega : a + N < N + M), dite_eq_left (by omega : b + N < N + M), dite_eq_left ha, dite_eq_left hb, h,
        submatrix_apply, fse_ge (by omega) (by omega : a + N < N + M), fse_ge (by omega) (by omega : b + N < N + M),
        fromBlocks_apply₂₂]
      simp only [Nat.add_sub_cancel]
    · rw [dite_eq_left (by omega : a + N < N + M), dite_eq_right (by omega : ¬ b + N < N + M), dite_eq_left ha, dite_eq_right hb]
  · rw [dite_eq_right (by omega : ¬ a + N < N + M), dite_eq_right ha]

/-! ### Murray–von Neumann equivalence gives homotopic classifying maps -/

section Iso

variable {p : ProjectionFamily X (Fin N)} {q : ProjectionFamily X (Fin M)}

/-- The cosine and sine of the rotation parameter. -/
def cR (t : ℝ) : ℝ := Real.cos (Real.pi * t / 2)
def sR (t : ℝ) : ℝ := Real.sin (Real.pi * t / 2)

theorem cs_one (t : ℝ) : cR t * cR t + sR t * sR t = 1 := by
  have := Real.cos_sq_add_sin_sq (Real.pi * t / 2); unfold cR sR; nlinarith [this]

/-- **The rotation family** on `I × X`. -/
def rotFam (e : ProjectionIso p q) : ProjectionFamily (I × X) (Fin (N + M)) where
  toFun z := rotM (cR z.1) (sR z.1) (p z.2) (q z.2) (e.hom z.2)
  continuous_toFun := by
    have hc : Continuous fun z : I × X => cR z.1 :=
      Real.continuous_cos.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).div_const 2)
    have hs : Continuous fun z : I × X => sR z.1 :=
      Real.continuous_sin.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).div_const 2)
    have hp : Continuous fun z : I × X => p z.2 := p.continuous.comp continuous_snd
    have hq : Continuous fun z : I × X => q z.2 := q.continuous.comp continuous_snd
    have hv : Continuous fun z : I × X => e.hom z.2 := e.continuous_hom.comp continuous_snd
    unfold rotM rotB
    exact (Continuous.matrix_fromBlocks (((hc.mul hc).smul hp)) ((hc.mul hs).smul hv.matrix_conjTranspose)
      ((hc.mul hs).smul hv) ((hs.mul hs).smul hq)).matrix_submatrix _ _
  isProjection z := rotM_proj (p.isStarProjection z.2) (q.isStarProjection z.2) (e.adjoint_mul z.2)
    (e.mul_adjoint z.2) (cs_one _)

theorem cR_zero : cR 0 = 1 := by simp [cR]
theorem sR_zero : sR 0 = 0 := by simp [sR]
theorem cR_one : cR 1 = 0 := by simp [cR, Real.cos_pi_div_two]
theorem sR_one : sR 1 = 1 := by simp [sR, Real.sin_pi_div_two]

/-- The start of the rotation is `clsOf p`. -/
theorem rot_start (e : ProjectionIso p q) (x : X) : clsOf (rotFam e) ((0 : I), x) = clsOf p x := by
  have hm : rotFam e ((0 : I), x) = (fromBlocks (p x) 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    change rotM (cR ((0 : I) : ℝ)) (sR ((0 : I) : ℝ)) _ _ _ = _
    rw [Set.Icc.coe_zero, cR_zero, sR_zero, rotM_zero]
  have hr : (rotFam e ((0 : I), x)).rank = (p x).rank :=
    (rank_rotM (p.isStarProjection x) (q.isStarProjection x) (e.adjoint_mul x) (e.mul_adjoint x) (cs_one _))
  refine sig_val_eq hr ?_
  exact padG_left (r := (p x).rank) ⟨p x, p.isStarProjection x, rfl⟩
    ⟨rotFam e ((0 : I), x), (rotFam e).isStarProjection _, hr⟩ hm

/-- The end of the rotation, as a map. -/
def rotEnd (e : ProjectionIso p q) : C(X, MS) := (clsOf (rotFam e)).comp ⟨fun x => ((1 : I), x), by fun_prop⟩

theorem rotEnd_shift [CompactSpace X] (e : ProjectionIso p q) : (clsOf q).Homotopic (rotEnd e) := by
  have hm : ∀ x, rotFam e ((1 : I), x) =
      (fromBlocks 0 0 0 (q x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := fun x => by
    change rotM (cR ((1 : I) : ℝ)) (sR ((1 : I) : ℝ)) _ _ _ = _
    rw [Set.Icc.coe_one, cR_one, sR_one, rotM_one]
  have hr : ∀ x, (rotFam e ((1 : I), x)).rank = (q x).rank := fun x => by
    have h0 : (rotFam e ((1 : I), x)).rank = (p x).rank :=
      rank_rotM (p.isStarProjection x) (q.isStarProjection x) (e.adjoint_mul x) (e.mul_adjoint x) (cs_one _)
    rw [h0]
    have h1 := rank_eq_trace (p.isStarProjection x).isIdempotentElem
    have h2 := rank_eq_trace (q.isStarProjection x).isIdempotentElem
    have h3 : (q x).trace = (p x).trace := by rw [← e.adjoint_mul x, ← e.mul_adjoint x, trace_mul_comm]
    exact_mod_cast h1.trans (h3.symm.trans h2.symm)
  refine homotopic_of_inj (fun a => a + N) (fun a b h => by simpa using h) _ _ (fun x => hr x) ?_ ?_
  · intro x Ii Jj hIJ
    change padG _ (N + M) ⟨rotFam e ((1 : I), x), (rotFam e).isStarProjection _, rfl⟩ Ii Jj = 0
    refine padG_right_zero _ (hm x) Ii Jj ?_
    rcases hIJ with h | h
    · by_contra hc; push_neg at hc; exact h (Ii - N) (by omega)
    · by_contra hc; push_neg at hc; exact h (Jj - N) (by omega)
  · intro x a b
    change padG _ (N + M) ⟨rotFam e ((1 : I), x), (rotFam e).isStarProjection _, rfl⟩ (a + N) (b + N) =
      padG _ M ⟨q x, q.isStarProjection x, rfl⟩ a b
    have h' : (⟨rotFam e ((1 : I), x), (rotFam e).isStarProjection _, hr x⟩ : Grass (q x).rank (N + M)).1 =
        (fromBlocks 0 0 0 (⟨q x, q.isStarProjection x, rfl⟩ : Grass (q x).rank M).1).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := hm x
    exact (congrFun (congrFun (padG_congr _ ⟨rotFam e ((1 : I), x), (rotFam e).isStarProjection _, hr x⟩ rfl)
      (a + N)) (b + N)).trans (padG_right_shift _ _ h' a b)

/-- **Murray–von Neumann equivalent projection families have homotopic classifying maps.** -/
theorem clsOf_homotopic_of_iso [CompactSpace X] (e : ProjectionIso p q) : (clsOf p).Homotopic (clsOf q) := by
  have h0 : (clsOf p).Homotopic (rotEnd e) :=
    ⟨⟨⟨fun z => clsOf (rotFam e) (z.1, z.2), (clsOf (rotFam e)).continuous⟩, fun x => rot_start e x,
      fun x => rfl⟩⟩
  exact h0.trans (rotEnd_shift e).symm

/-- **Isomorphic projection families define the same class.** -/
theorem vectS_eq_of_iso [CompactSpace X] (e : ProjectionIso p q) :
    (⟦clsOf p⟧ : VectS X) = ⟦clsOf q⟧ :=
  Quotient.sound (clsOf_homotopic_of_iso e)

end Iso

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap
