module

public import StableAdams.Topology.Grassmannian.ColumnSpaceProjection
public import StableAdams.Topology.Grassmannian.DirectSum.LeftUnitAssociativity
public import Mathlib.Data.Bundle
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Topology.Grassmannian.FrameBundle
public import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uniqueness of classifying maps up to homotopy

* `projEq_of_le`: two orthogonal projections of the same rank with `Q P = P` are equal (trace argument);
* `ilM B C`: the interleaved matrix (rows of `B` on even, rows of `C` on odd coordinates), with its Gram matrix
  `BᴴB + CᴴC` (`gram_ilM`), right multiplication (`ilM_mul`) and the padded projections of `ilM B 0`, `ilM 0 C`
  (`padG_ilM_left`, `padG_ilM_right`);
* **`rotHomotopyCls f g A`**: for `f, g : X → G(n, K)` and a continuous `A : X → End(ℂᴷ)` carrying `range f(x)`
  injectively into `range g(x)`, the homotopy `t ↦ colQ [(1 - t) F(x) | t A(x) F(x)]` (interleaved, `F(x)` any local
  frame of `f(x)`; independent of the frame by `colQ_mul`) from `f ⊕ 0` to `0 ⊕ g` in `G∞(n)`;
* **`homotopic_of_fibreIso`**: hence `f ≃ g` in `G∞(n)` (with the unit homotopies `unitRHomotopy`,
  `unitLHomotopy`);
* **`homotopic_of_pullbackIso`**: two maps `f, g : X → G(n, K)` whose pullbacks of the tautological bundle are
  isomorphic over `X` by a fibrewise linear homeomorphism are homotopic after stabilization to `G∞(n)`;
  hence any two presentations of a bundle through the same ambient `ℂᴷ` give homotopic maps to `G∞(n)`
  (`classifying_unique`).
-/

noncomputable section

open Matrix Set Function Topology Bundle
open scoped ComplexOrder MatrixOrder unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n K : ℕ}

/-! ### Projections of the same rank -/

theorem projEq_of_le {P Q : Matrix (Fin K) (Fin K) ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hQP : Q * P = P) (hr : P.rank = Q.rank) : P = Q := by
  have hPs : Pᴴ = P := (Matrix.star_eq_conjTranspose P).symm.trans hP.isSelfAdjoint.star_eq
  have hQs : Qᴴ = Q := (Matrix.star_eq_conjTranspose Q).symm.trans hQ.isSelfAdjoint.star_eq
  have hPQ : P * Q = P := by
    have := congrArg Matrix.conjTranspose hQP
    rwa [Matrix.conjTranspose_mul, hPs, hQs] at this
  set D := Q - P with hD
  have hDs : Dᴴ = D := by
    rw [hD, Matrix.conjTranspose_sub, hPs, hQs]
  have hDD : D * D = D := by
    rw [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.isIdempotentElem.eq, hQP, hPQ,
      hP.isIdempotentElem.eq]
    abel
  have htr : D.trace = 0 := by
    rw [hD, Matrix.trace_sub, ← rank_eq_trace hQ.isIdempotentElem, ← rank_eq_trace hP.isIdempotentElem, hr,
      sub_self]
  have h0 : (Dᴴ * D).trace = 0 := by rw [hDs, hDD, htr]
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := D)).1 h0
  rw [hD] at this
  exact (sub_eq_zero.1 this).symm

/-! ### Interleaved matrices -/

/-- The interleaved matrix: `B` on the even rows, `C` on the odd rows. -/
def ilM (B C : Matrix (Fin K) (Fin n) ℂ) : Matrix (Fin (K * 2)) (Fin n) ℂ :=
  Matrix.of fun r a => if r.1 % 2 = 0 then B ⟨r.1 / 2, by omega⟩ a else C ⟨r.1 / 2, by omega⟩ a

theorem sum_il (φ : Fin (K * 2) → ℂ) :
    ∑ r, φ r = ∑ a : Fin K, φ ⟨2 * a.1, by omega⟩ + ∑ b : Fin K, φ ⟨2 * b.1 + 1, by omega⟩ := by
  rw [← (ilEquiv K).symm.sum_comp, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => congrArg φ ?_
  · change ilBwd K (Fin.castAdd K i) = _
    unfold ilBwd
    rw [Fin.addCases_left]
  · change ilBwd K (Fin.natAdd K i) = _
    unfold ilBwd
    rw [Fin.addCases_right]

theorem gram_ilM (B C : Matrix (Fin K) (Fin n) ℂ) : (ilM B C)ᴴ * ilM B C = Bᴴ * B + Cᴴ * C := by
  ext a b
  rw [Matrix.mul_apply, sum_il, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [ilM, Matrix.conjTranspose_apply, show (2 * i.1) % 2 = 0 by omega, show 2 * i.1 / 2 = i.1 by omega]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [ilM, Matrix.conjTranspose_apply, show (2 * i.1 + 1) / 2 = i.1 by omega]

theorem ilM_mul (B C : Matrix (Fin K) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    ilM B C * D = ilM (B * D) (C * D) := by
  ext r b
  simp only [ilM, Matrix.mul_apply, Matrix.of_apply]
  split_ifs <;> rfl

theorem ilM_mulVec_eq_zero {B C : Matrix (Fin K) (Fin n) ℂ} {y : Fin n → ℂ} (h : ilM B C *ᵥ y = 0) :
    B *ᵥ y = 0 ∧ C *ᵥ y = 0 := by
  constructor
  · funext a
    have := congrFun h ⟨2 * a.1, by omega⟩
    simpa [ilM, Matrix.mulVec, dotProduct, show (2 * a.1) % 2 = 0 by omega, show 2 * a.1 / 2 = a.1 by omega]
      using this
  · funext a
    have := congrFun h ⟨2 * a.1 + 1, by omega⟩
    simpa [ilM, Matrix.mulVec, dotProduct, show ¬ (2 * a.1 + 1) % 2 = 0 by omega,
      show (2 * a.1 + 1) / 2 = a.1 by omega] using this

theorem qMat_ilM_left (B : Matrix (Fin K) (Fin n) ℂ) (r r' : Fin (K * 2)) :
    qMat (ilM B 0) r r' = if r.1 % 2 = 0 ∧ r'.1 % 2 = 0 then qMat B ⟨r.1 / 2, by omega⟩ ⟨r'.1 / 2, by omega⟩
      else 0 := by
  simp only [qMat, Matrix.mul_apply, Matrix.conjTranspose_apply, ilM, Matrix.of_apply]
  by_cases h1 : r.1 % 2 = 0 <;> by_cases h2 : r'.1 % 2 = 0 <;> simp [h1, h2]

theorem qMat_ilM_right (C : Matrix (Fin K) (Fin n) ℂ) (r r' : Fin (K * 2)) :
    qMat (ilM 0 C) r r' = if ¬ r.1 % 2 = 0 ∧ ¬ r'.1 % 2 = 0 then qMat C ⟨r.1 / 2, by omega⟩ ⟨r'.1 / 2, by omega⟩
      else 0 := by
  simp only [qMat, Matrix.mul_apply, Matrix.conjTranspose_apply, ilM, Matrix.of_apply]
  by_cases h1 : r.1 % 2 = 0 <;> by_cases h2 : r'.1 % 2 = 0 <;> simp [h1, h2]

theorem padG_ilM_left (B : Matrix (Fin K) (Fin n) ℂ) (P' : Grass n (K * 2)) (P : Grass n K)
    (h' : P'.1 = qMat (ilM B 0)) (h : P.1 = qMat B) :
    padG n (K * 2) P' = ilGfun (padG n K P) (fun _ _ => 0) := by
  funext i j
  simp only [padG, ilGfun, h', h]
  by_cases hi : i < K * 2 <;> by_cases hj : j < K * 2 <;>
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0 <;>
    simp [hi, hj, h1, h2, qMat_ilM_left, show i / 2 < K ↔ i < K * 2 by omega,
      show j / 2 < K ↔ j < K * 2 by omega]

theorem padG_ilM_right (C : Matrix (Fin K) (Fin n) ℂ) (P' : Grass n (K * 2)) (Q : Grass n K)
    (h' : P'.1 = qMat (ilM 0 C)) (h : Q.1 = qMat C) :
    padG n (K * 2) P' = ilGfun (fun _ _ => 0) (padG n K Q) := by
  funext i j
  simp only [padG, ilGfun, h', h]
  by_cases hi : i < K * 2 <;> by_cases hj : j < K * 2 <;>
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0 <;>
    simp [hi, hj, h1, h2, qMat_ilM_right, show i / 2 < K ↔ i < K * 2 by omega,
      show j / 2 < K ↔ j < K * 2 by omega]

/-! ### The rotation homotopy -/

section Rot

variable {X : Type} [TopologicalSpace X] (f g : C(X, Grass n K)) (A : C(X, Matrix (Fin K) (Fin K) ℂ))
  (hA : ∀ x, (g x).1 * (A x * (f x).1) = A x * (f x).1)
  (hinj : ∀ x (v : Fin K → ℂ), (f x).1 *ᵥ v = v → A x *ᵥ v = 0 → v = 0)

/-- The rotation matrix `[(1 - t) F | t A F]`, interleaved. -/
def rotM (t : I) (x : X) (F : Matrix (Fin K) (Fin n) ℂ) : Matrix (Fin (K * 2)) (Fin n) ℂ :=
  ilM (((1 - (t : ℝ) : ℝ) : ℂ) • F) (((t : ℝ) : ℂ) • (A x * F))

theorem frame_fix {F : Frame n K} {x : X} (hF : q F = f x) : (f x).1 * F.1 = F.1 := by
  have h : (f x).1 = F.1 * F.1ᴴ := (congrArg Subtype.val hF).symm
  rw [h, Matrix.mul_assoc, show F.1ᴴ * F.1 = 1 from F.2, Matrix.mul_one]

include hinj in
theorem mulVec_AF_eq_zero {x : X} {F : Frame n K} (hF : q F = f x) {y : Fin n → ℂ}
    (h : (A x * F.1) *ᵥ y = 0) : y = 0 := by
  have hF1 : F.1ᴴ * F.1 = 1 := F.2
  have hFy : F.1 *ᵥ y = 0 := by
    rw [← Matrix.mulVec_mulVec] at h
    have hfix : (f x).1 *ᵥ (F.1 *ᵥ y) = F.1 *ᵥ y := by rw [Matrix.mulVec_mulVec, frame_fix f hF]
    exact hinj x _ hfix h
  have := congrArg (fun w => F.1ᴴ *ᵥ w) hFy
  simpa [Matrix.mulVec_mulVec, hF1] using this

include hinj in
theorem rotM_injective (t : I) {x : X} {F : Frame n K} (hF : q F = f x) : Injective (rotM A t x F.1).mulVec := by
  have hF1 : F.1ᴴ * F.1 = 1 := F.2
  have hFinj : ∀ y, F.1 *ᵥ y = 0 → y = 0 := fun y hy => by
    have := congrArg (fun w => F.1ᴴ *ᵥ w) hy
    simpa [Matrix.mulVec_mulVec, hF1] using this
  have key : ∀ y, rotM A t x F.1 *ᵥ y = 0 → y = 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := ilM_mulVec_eq_zero hy
    rw [Matrix.smul_mulVec] at h1 h2
    by_cases ht : (1 - (t : ℝ) : ℝ) = 0
    · have ht' : ((t : ℝ) : ℂ) ≠ 0 := by
        have : (t : ℝ) = 1 := by linarith
        rw [this]; norm_num
      exact mulVec_AF_eq_zero f A hinj hF ((smul_eq_zero.1 h2).resolve_left ht')
    · have hc : (((1 - (t : ℝ) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast ht
      exact hFinj y ((smul_eq_zero.1 h1).resolve_left hc)
  intro y y' h
  exact sub_eq_zero.1 (key (y - y') (by rw [Matrix.mulVec_sub, h, sub_self]))

include hinj in
theorem posDef_rotM (t : I) {x : X} {F : Frame n K} (hF : q F = f x) :
    ((rotM A t x F.1)ᴴ * rotM A t x F.1).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (rotM_injective f A hinj t hF)

theorem rotM_change (t : I) (x : X) {F F' : Frame n K} (hq : q F = q F') :
    rotM A t x F'.1 = rotM A t x F.1 * (F.1ᴴ * F'.1) := by
  have hF' : F.1 * (F.1ᴴ * F'.1) = F'.1 := by
    have h : F.1 * F.1ᴴ = F'.1 * F'.1ᴴ := congrArg Subtype.val hq
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, show F'.1ᴴ * F'.1 = 1 from F'.2, Matrix.mul_one]
  rw [rotM, rotM, ilM_mul, Matrix.smul_mul, Matrix.smul_mul, hF', Matrix.mul_assoc, hF']

/-- A chosen frame of `f(x)`. -/
def frOf (x : X) : Frame n K := (q_surjective (f x)).choose

theorem q_frOf (x : X) : q (frOf f x) = f x := (q_surjective (f x)).choose_spec

/-- The rotation projection. -/
def rotP (p : I × X) : Matrix (Fin (K * 2)) (Fin (K * 2)) ℂ := colQ (rotM A p.1 p.2 (frOf f p.2).1)

include hinj in
theorem rotP_eq (p : I × X) {F : Frame n K} (hF : q F = f p.2) : rotP f A p = colQ (rotM A p.1 p.2 F.1) := by
  have hq : q (frOf f p.2) = q F := (q_frOf f p.2).trans hF.symm
  rw [rotP, rotM_change A p.1 p.2 hq.symm]
  exact colQ_mul (posDef_rotM f A hinj p.1 hF) _ (by
    rw [← rotM_change A p.1 p.2 hq.symm]; exact posDef_rotM f A hinj p.1 (q_frOf f p.2))

include hinj in
theorem continuous_rotP : Continuous (rotP f A) := by
  classical
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  let V₀ := frOf f p₀.2
  let U : Set (I × X) := {p | f p.2 ∈ chart V₀}
  have hU : IsOpen U := (isOpen_chart V₀).preimage (f.continuous.comp continuous_snd)
  have hp₀ : p₀ ∈ U := by
    change f p₀.2 ∈ chart V₀
    rw [← q_frOf f p₀.2]; exact mem_chart_self V₀
  let sFr : I × X → Frame n K := fun p => if h : f p.2 ∈ chart V₀ then sec V₀ ⟨f p.2, h⟩ else frOf f p.2
  have hsq : ∀ p, q (sFr p) = f p.2 := fun p => by
    by_cases h : f p.2 ∈ chart V₀
    · simp only [sFr, h, ↓reduceDIte]; exact q_sec V₀ ⟨f p.2, h⟩
    · simp only [sFr, h, ↓reduceDIte]; exact q_frOf f p.2
  have hsF : ContinuousOn (fun p => (sFr p).1) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (U.domRestrict fun p => (sFr p).1) = fun p : U => (sec V₀ ⟨f p.1.2, p.2⟩).1 := by
      funext p
      have hp : f p.1.2 ∈ chart V₀ := p.2
      simp only [Set.domRestrict_apply, sFr, hp, ↓reduceDIte]
    rw [this]
    exact continuous_subtype_val.comp ((continuous_sec V₀).comp
      ((f.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
  have hM : ContinuousOn (fun p : I × X => rotM A p.1 p.2 (sFr p).1) U := by
    rw [continuousOn_iff_continuous_domRestrict] at hsF ⊢
    have hc1 : Continuous fun p : U => ((((1 - (p.1.1 : ℝ) : ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)))
    have hc2 : Continuous fun p : U => (((p.1.1 : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hA' : Continuous fun p : U => A p.1.2 := A.continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hB : Continuous fun p : U => ((((1 - (p.1.1 : ℝ) : ℝ)) : ℂ)) • (sFr p.1).1 := hc1.smul hsF
    have hC : Continuous fun p : U => (((p.1.1 : ℝ)) : ℂ) • (A p.1.2 * (sFr p.1).1) :=
      hc2.smul (hA'.matrix_mul hsF)
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [Set.domRestrict_apply, rotM, ilM, Matrix.of_apply]
    split_ifs
    · exact (continuous_apply a).comp ((continuous_apply _).comp hB)
    · exact (continuous_apply a).comp ((continuous_apply _).comp hC)
  have hpd : ∀ p ∈ U, ((rotM A p.1 p.2 (sFr p).1)ᴴ * rotM A p.1 p.2 (sFr p).1).PosDef := fun p _ =>
    posDef_rotM f A hinj p.1 (hsq p)
  have hcq := continuousOn_colQ _ hM hpd
  refine (hcq.continuousAt (hU.mem_nhds hp₀)).congr ?_
  filter_upwards [hU.mem_nhds hp₀] with p _
  exact (rotP_eq f A hinj p (hsq p)).symm

include hinj in
theorem rotP_mem (p : I × X) : rotP f A p ∈ Grass n (K * 2) :=
  colQ_mem (posDef_rotM f A hinj p.1 (q_frOf f p.2))

/-- `X → G∞(n)`, the stabilization of a map to `G(n, K)`. -/
def ginfC (f : C(X, Grass n K)) : C(X, Ginf n) := ⟨fun x => stgG n K (f x), (Union.continuous_stg _ K).comp f.continuous⟩

include hA hinj in
/-- **The rotation homotopy** from `f ⊕ 0` to `0 ⊕ g` in `G∞(n)`. -/
def rotHomotopyCls : ContinuousMap.Homotopy ((unitR n).comp (ginfC f)) ((unitL n).comp (ginfC g)) where
  toFun p := stgG n (K * 2) ⟨rotP f A p, rotP_mem f A hinj p⟩
  continuous_toFun := (Union.continuous_stg _ _).comp ((continuous_rotP f A hinj).subtype_mk _)
  map_zero_left x := by
    apply Subtype.ext
    change padG n (K * 2) _ = ilGfun (padG n K (f x)) (fun _ _ => 0)
    have hF := q_frOf f x
    have h0 : rotM A 0 x (frOf f x).1 = ilM (frOf f x).1 0 := by
      simp [rotM]
    refine padG_ilM_left (frOf f x).1 _ (f x) ?_ (congrArg Subtype.val hF).symm
    change colQ (rotM A 0 x (frOf f x).1) = _
    rw [h0, colQ, normF, normalize_of_gram_one _ (by rw [gram_ilM, (frOf f x).2]; simp)]
  map_one_left x := by
    apply Subtype.ext
    change padG n (K * 2) _ = ilGfun (fun _ _ => 0) (padG n K (g x))
    have hF := q_frOf f x
    set F := (frOf f x).1
    set C := A x * F
    have h1 : rotM A 1 x F = ilM 0 C := by simp [rotM, C]
    have hCinj : Injective C.mulVec := fun y y' h =>
      sub_eq_zero.1 (mulVec_AF_eq_zero f A hinj hF (by rw [Matrix.mulVec_sub, h, sub_self]))
    have hCpd : (Cᴴ * C).PosDef := Matrix.PosDef.conjTranspose_mul_self _ hCinj
    have hgram : (ilM 0 C)ᴴ * ilM 0 C = Cᴴ * C := by rw [gram_ilM]; simp
    have hnorm : normF (ilM 0 C) = ilM 0 (normF C) := by
      rw [normF, hgram, ilM_mul, Matrix.zero_mul]; rfl
    have hfix : (f x).1 * F = F := frame_fix f hF
    have hgC : (g x).1 * C = C := by
      change (g x).1 * (A x * F) = A x * F
      calc (g x).1 * (A x * F) = (g x).1 * (A x * (f x).1) * F := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hfix]
        _ = A x * (f x).1 * F := by rw [hA x]
        _ = A x * F := by rw [Matrix.mul_assoc, hfix]
    have hQ : (g x).1 = colQ C := by
      have hgV : (g x).1 * normF C = normF C := by rw [normF, ← Matrix.mul_assoc, hgC]
      refine (projEq_of_le (colQ_mem hCpd).1 (g x).2.1 ?_ ((colQ_mem hCpd).2.trans (g x).2.2.symm)).symm
      rw [colQ, qMat, ← Matrix.mul_assoc, hgV]
    refine padG_ilM_right (normF C) _ (g x) ?_ hQ
    change colQ (rotM A 1 x F) = _
    rw [h1, colQ, hnorm]

include hA hinj in
/-- **Two maps related by a fibrewise injection of tautological bundles are homotopic in `G∞(n)`.** -/
theorem homotopic_of_fibreIso : (ginfC f).Homotopic (ginfC g) := by
  have h1 : (ginfC f).Homotopic ((unitR n).comp (ginfC f)) :=
    ⟨((unitRHomotopy n).compContinuousMap (ginfC f)).cast (ContinuousMap.id_comp _) rfl⟩
  have h3 : (ginfC g).Homotopic ((unitL n).comp (ginfC g)) :=
    ⟨((unitLHomotopy n).compContinuousMap (ginfC g)).cast (ContinuousMap.id_comp _) rfl⟩
  exact h1.trans (⟨rotHomotopyCls f g A hA hinj⟩ : ContinuousMap.Homotopic _ _) |>.trans h3.symm

end Rot

/-! ### From an isomorphism of pullbacks -/

section Pullback

variable {X : Type} [TopologicalSpace X]

/-- The pullback of the tautological bundle along `f`, as a subspace of `X × ℂᴷ`. -/
abbrev PbOf (f : C(X, Grass n K)) : Type := {p : X × (Fin K → ℂ) // (f p.1).1 *ᵥ p.2 = p.2}

theorem fidem (f : C(X, Grass n K)) (x : X) (w : Fin K → ℂ) :
    (f x).1 *ᵥ ((f x).1 *ᵥ w) = (f x).1 *ᵥ w := by
  rw [Matrix.mulVec_mulVec, (f x).2.1.isIdempotentElem.eq]

variable (f g : C(X, Grass n K)) (Θ : PbOf f ≃ₜ PbOf g) (hfst : ∀ p, (Θ p).1.1 = p.1.1)
  (hadd : ∀ x (v w : Fin K → ℂ) (hv : (f x).1 *ᵥ v = v) (hw : (f x).1 *ᵥ w = w),
    (Θ ⟨(x, v + w), by rw [Matrix.mulVec_add, hv, hw]⟩).1.2 = (Θ ⟨(x, v), hv⟩).1.2 + (Θ ⟨(x, w), hw⟩).1.2)
  (hsmul : ∀ x (c : ℂ) (v : Fin K → ℂ) (hv : (f x).1 *ᵥ v = v),
    (Θ ⟨(x, c • v), by rw [Matrix.mulVec_smul, hv]⟩).1.2 = c • (Θ ⟨(x, v), hv⟩).1.2)

/-- The fibre map `w ↦ Θ(x, f(x) w)`. -/
def thetaL (x : X) : (Fin K → ℂ) →ₗ[ℂ] (Fin K → ℂ) where
  toFun w := (Θ ⟨(x, (f x).1 *ᵥ w), fidem f x w⟩).1.2
  map_add' w w' := by
    have e : (⟨(x, (f x).1 *ᵥ (w + w')), fidem f x (w + w')⟩ : PbOf f) =
        ⟨(x, (f x).1 *ᵥ w + (f x).1 *ᵥ w'), by rw [Matrix.mulVec_add, fidem f x w, fidem f x w']⟩ :=
      Subtype.ext (by simp [Matrix.mulVec_add])
    change (Θ _).1.2 = (Θ _).1.2 + (Θ _).1.2
    rw [e]
    exact hadd x _ _ (fidem f x w) (fidem f x w')
  map_smul' c w := by
    have e : (⟨(x, (f x).1 *ᵥ (c • w)), fidem f x (c • w)⟩ : PbOf f) =
        ⟨(x, c • ((f x).1 *ᵥ w)), by rw [Matrix.mulVec_smul, fidem f x w]⟩ :=
      Subtype.ext (by simp [Matrix.mulVec_smul])
    change (Θ _).1.2 = c • (Θ _).1.2
    rw [e]
    exact hsmul x c _ (fidem f x w)

/-- The matrix of the fibre map. -/
def thetaA : C(X, Matrix (Fin K) (Fin K) ℂ) :=
  ⟨fun x => LinearMap.toMatrix' (thetaL f g Θ hadd hsmul x), by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [LinearMap.toMatrix'_apply]
    have hc : Continuous fun x : X => (⟨(x, (f x).1 *ᵥ Pi.single j 1), fidem f x _⟩ : PbOf f) :=
      (continuous_id.prodMk ((continuous_subtype_val.comp f.continuous).matrix_mulVec continuous_const)).subtype_mk _
    exact (continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp (Θ.continuous.comp hc)))⟩

theorem thetaA_mulVec (x : X) (w : Fin K → ℂ) :
    thetaA f g Θ hadd hsmul x *ᵥ w = (Θ ⟨(x, (f x).1 *ᵥ w), fidem f x w⟩).1.2 :=
  LinearMap.toMatrix'_mulVec _ _

include hfst in
theorem thetaA_range (x : X) :
    (g x).1 * (thetaA f g Θ hadd hsmul x * (f x).1) = thetaA f g Θ hadd hsmul x * (f x).1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun w => ?_
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, thetaA_mulVec]
  have h := (Θ ⟨(x, (f x).1 *ᵥ ((f x).1 *ᵥ w)), fidem f x _⟩).2
  rw [hfst] at h
  exact h

include hfst in
theorem thetaA_inj (x : X) (v : Fin K → ℂ) (hv : (f x).1 *ᵥ v = v) (h0 : thetaA f g Θ hadd hsmul x *ᵥ v = 0) :
    v = 0 := by
  rw [thetaA_mulVec] at h0
  have e1 : (⟨(x, (f x).1 *ᵥ v), fidem f x v⟩ : PbOf f) = ⟨(x, v), hv⟩ := Subtype.ext (by simp [hv])
  have hz : (f x).1 *ᵥ (0 : Fin K → ℂ) = 0 := Matrix.mulVec_zero _
  have hzpt : (⟨(x, (0 : ℂ) • v), by rw [Matrix.mulVec_smul, hv]⟩ : PbOf f) = ⟨(x, 0), hz⟩ :=
    Subtype.ext (by simp)
  have e0 : (Θ ⟨(x, 0), hz⟩).1.2 = 0 := by
    rw [← hzpt, hsmul x 0 v hv, zero_smul]
  have hΘ : Θ ⟨(x, v), hv⟩ = Θ ⟨(x, 0), hz⟩ := by
    apply Subtype.ext
    refine Prod.ext ((hfst ⟨(x, v), hv⟩).trans (hfst ⟨(x, 0), hz⟩).symm) ?_
    rw [← e1, h0, e0]
  have := congrArg (fun p : PbOf f => p.1.2) (Θ.injective hΘ)
  simpa using this

include hfst hadd hsmul in
/-- **Maps whose pullbacks of the tautological bundle are isomorphic over `X` are homotopic in `G∞(n)`.** -/
theorem homotopic_of_pullbackIso : (ginfC f).Homotopic (ginfC g) :=
  homotopic_of_fibreIso f g (thetaA f g Θ hadd hsmul) (thetaA_range f g Θ hfst hadd hsmul)
    (thetaA_inj f g Θ hfst hadd hsmul)

end Pullback

/-! ### Uniqueness of the classifying map of a bundle -/

section Bundle

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]

/-- A presentation of a bundle as the pullback of the tautological bundle along `f`. -/
structure Presentation (f : C(X, Grass n K)) where
  Ψ : TotalSpace (Fin n → ℂ) E ≃ₜ PbOf f
  fst : ∀ v, (Ψ v).1.1 = v.proj
  add : ∀ x (v w : E x), (Ψ ⟨x, v + w⟩).1.2 = (Ψ ⟨x, v⟩).1.2 + (Ψ ⟨x, w⟩).1.2
  smul : ∀ x (c : ℂ) (v : E x), (Ψ ⟨x, c • v⟩).1.2 = c • (Ψ ⟨x, v⟩).1.2

variable {f g : C(X, Grass n K)}

theorem Presentation.exists_fibre (P : Presentation (E := E) f) (p : PbOf f) :
    ∃ e : E p.1.1, P.Ψ.symm p = ⟨p.1.1, e⟩ := by
  have h : (P.Ψ.symm p).proj = p.1.1 := by
    have := P.fst (P.Ψ.symm p)
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  generalize P.Ψ.symm p = u at h ⊢
  obtain ⟨y, e⟩ := u
  change y = p.1.1 at h
  subst h
  exact ⟨e, rfl⟩

theorem Presentation.symm_mk (P : Presentation (E := E) f) {x : X} (e : E x) (v : Fin K → ℂ)
    (hv : (f x).1 *ᵥ v = v) (h : (P.Ψ ⟨x, e⟩).1.2 = v) : P.Ψ.symm ⟨(x, v), hv⟩ = ⟨x, e⟩ := by
  rw [Homeomorph.symm_apply_eq]
  exact (Subtype.ext (Prod.ext (P.fst _) h)).symm

/-- **Any two presentations of a bundle as pullbacks of the tautological bundle give homotopic maps to
`G∞(n)`.** -/
theorem classifying_unique (P₁ : Presentation (E := E) f) (P₂ : Presentation (E := E) g) :
    (ginfC f).Homotopic (ginfC g) := by
  refine homotopic_of_pullbackIso f g (P₁.Ψ.symm.trans P₂.Ψ) (fun p => ?_) (fun x v w hv hw => ?_)
    (fun x c v hv => ?_)
  · obtain ⟨e, he⟩ := P₁.exists_fibre p
    change (P₂.Ψ (P₁.Ψ.symm p)).1.1 = _
    rw [he, P₂.fst]
  · obtain ⟨a, ha⟩ := P₁.exists_fibre ⟨(x, v), hv⟩
    obtain ⟨b, hb⟩ := P₁.exists_fibre ⟨(x, w), hw⟩
    have hva : (P₁.Ψ ⟨x, a⟩).1.2 = v := by
      have := congrArg (fun p => (P₁.Ψ p).1.2) ha; simpa using this.symm
    have hwb : (P₁.Ψ ⟨x, b⟩).1.2 = w := by
      have := congrArg (fun p => (P₁.Ψ p).1.2) hb; simpa using this.symm
    have hs := P₁.symm_mk (a + b) (v + w) (by rw [Matrix.mulVec_add, hv, hw]) (by rw [P₁.add, hva, hwb])
    change (P₂.Ψ (P₁.Ψ.symm _)).1.2 = (P₂.Ψ (P₁.Ψ.symm _)).1.2 + (P₂.Ψ (P₁.Ψ.symm _)).1.2
    rw [hs, ha, hb, P₂.add]
  · obtain ⟨a, ha⟩ := P₁.exists_fibre ⟨(x, v), hv⟩
    have hva : (P₁.Ψ ⟨x, a⟩).1.2 = v := by
      have := congrArg (fun p => (P₁.Ψ p).1.2) ha; simpa using this.symm
    have hs := P₁.symm_mk (c • a) (c • v) (by rw [Matrix.mulVec_smul, hv]) (by rw [P₁.smul, hva])
    change (P₂.Ψ (P₁.Ψ.symm _)).1.2 = c • (P₂.Ψ (P₁.Ψ.symm _)).1.2
    rw [hs, ha, P₂.smul]

end Bundle

end StableAdams.ConnectiveComplexKTheory.KGeom
