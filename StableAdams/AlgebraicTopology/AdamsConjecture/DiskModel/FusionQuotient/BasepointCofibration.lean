module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffQuotient
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.Cofibration.PointClosedHEP
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.RadiusConeVector
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Equivariance
import StableAdams.Topology.Compactness.CompactlyGenerated.ProdLocallyCompact
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The basepoint of the Hausdorff face-fusion object is a cofibration

A radial squeeze of every block, pushing radii `≤ t/2` to the cone point and fixing radius `1`, commutes with the
actual realized `(𝒟, GL)` tensor in mapping-cone coordinates (cp `rad_xrMC_tXR`, `cvec_xrMC_tXR`: the tensor is
(minimum radius, concatenated cone vector)), with the blockwise linear action and with relabelling. It therefore
descends to the Hausdorff object `ZT M` and, with the minimal block radius, is regular NDR data for the
basepoint.

* `sqI`, `continuous_sqI`, `sqI_zero_right`, `sqI_one`, `sqI_zero_left`, `sqI_mono`, `sqI_eq_zero`: the radial
  reparametrization;
* `sqC`, `continuous_sqC`, `rad_sqC`, `cvec_sqC`, `mc_ext`, **`sqC_xrMC_tXR`**, `sqC_coneLin`, `sqC_zero`: the squeeze
  of one block;
* `sqS`, `sqP`, `zRelB_sqP`, `sqB`, `sqK`, `continuous_sqK`, `sqT`, `continuous_sqT`: the squeeze of the object;
* `mradS`, `uP`, `uB`, `uK`, `uT`, `continuous_uT`: the minimal-radius function;
* **`ndrT`**, **`pointHEP_ptT`**, **`hasHEPk_ptT`**: regular NDR data and the k-ified HEP of the basepoint of `ZT M`.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open StableAdams.SimplicialSpaceRealization (MCone mcBase)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

/-! ### The radial reparametrization -/

/-- The radial squeeze at time `t`: `τ ↦ (τ - t/2) / (1 - t/2)`, clamped to `[0, 1]`. -/
def sqI (t τ : I) : I := Set.projIcc 0 1 zero_le_one (((τ : ℝ) - (t : ℝ) / 2) / (1 - (t : ℝ) / 2))

lemma sqI_den_pos (t : I) : 0 < 1 - (t : ℝ) / 2 := by linarith [t.2.2]

theorem continuous_sqI : Continuous fun p : I × I => sqI p.1 p.2 := by
  refine continuous_projIcc.comp ?_
  refine Continuous.div (f := fun p : I × I => (p.2 : ℝ) - (p.1 : ℝ) / 2)
    (g := fun p : I × I => 1 - (p.1 : ℝ) / 2) (by fun_prop) (by fun_prop)
    fun p => (sqI_den_pos p.1).ne'

theorem sqI_zero_right (t : I) : sqI t 0 = 0 := by
  unfold sqI
  refine Set.projIcc_of_le_left _ ?_
  rw [div_le_iff₀ (sqI_den_pos t)]
  simp only [Set.Icc.coe_zero, zero_sub, zero_mul]
  linarith [t.2.1]

theorem sqI_one (t : I) : sqI t 1 = 1 := by
  unfold sqI
  refine Set.projIcc_of_right_le _ ?_
  rw [le_div_iff₀ (sqI_den_pos t)]
  simp

theorem sqI_zero_left (τ : I) : sqI 0 τ = τ := by
  unfold sqI
  simp only [Set.Icc.coe_zero, zero_div, sub_zero, div_one]
  exact Set.projIcc_val zero_le_one τ

theorem sqI_mono (t : I) : Monotone (sqI t) := fun a b hab => by
  unfold sqI
  refine Set.monotone_projIcc _ ?_
  refine div_le_div_of_nonneg_right ?_ (sqI_den_pos t).le
  have : (a : ℝ) ≤ b := hab
  linarith

theorem sqI_eq_zero {t τ : I} (h : 2 * (τ : ℝ) ≤ t) : sqI t τ = 0 := by
  unfold sqI
  refine Set.projIcc_of_le_left _ ?_
  rw [div_le_iff₀ (sqI_den_pos t)]
  simp only [zero_mul]
  linarith

theorem sqI_min (t a b : I) : sqI t (min a b) = min (sqI t a) (sqI t b) := (sqI_mono t).map_min

/-! ### The squeeze of one block -/

variable {n : ℕ}

/-- The squeeze on generators. -/
def sqGen (t : I) : Unit ⊕ V n ⊕ (Vo n × I) → Unit ⊕ V n ⊕ (Vo n × I) :=
  Sum.map id (Sum.map id fun p => (p.1, sqI t p.2))

theorem sqGen_rel (t : I) {a b : Unit ⊕ V n ⊕ (Vo n × I)} (h : StableAdams.SimplicialSpaceRealization.MRel (iota n) a b) :
    StableAdams.SimplicialSpaceRealization.MRel (iota n) (sqGen t a) (sqGen t b) := by
  cases h with
  | zero x =>
    show StableAdams.SimplicialSpaceRealization.MRel (iota n) (.inr (.inr (x, sqI t 0))) (.inl ())
    rw [sqI_zero_right]
    exact StableAdams.SimplicialSpaceRealization.MRel.zero x
  | one x =>
    show StableAdams.SimplicialSpaceRealization.MRel (iota n) (.inr (.inr (x, sqI t 1))) (.inr (.inl (iota n x)))
    rw [sqI_one]
    exact StableAdams.SimplicialSpaceRealization.MRel.one x

/-- **The squeeze of one block.** -/
def sqC (t : I) : MCone (iota n) → MCone (iota n) := Quot.map (sqGen t) fun _ _ h => sqGen_rel t h

theorem continuous_sqGen : Continuous fun p : (Unit ⊕ V n ⊕ (Vo n × I)) × I => sqGen p.2 p.1 := by
  rw [← (Homeomorph.sumProdDistrib (X := Unit) (Y := V n ⊕ (Vo n × I)) (Z := I)).symm.comp_continuous_iff']
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact (continuous_inl (X := Unit) (Y := V n ⊕ (Vo n × I))).comp continuous_fst
  · refine (continuous_inr (X := Unit) (Y := V n ⊕ (Vo n × I))).comp ?_
    rw [← (Homeomorph.sumProdDistrib (X := V n) (Y := Vo n × I) (Z := I)).symm.comp_continuous_iff']
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact (continuous_inl (X := V n) (Y := Vo n × I)).comp continuous_fst
    · have hs : Continuous fun q : (Vo n × I) × I => sqI q.2 q.1.2 :=
        Continuous.comp (g := fun p : I × I => sqI p.1 p.2)
          (f := fun q : (Vo n × I) × I => (q.2, q.1.2)) continuous_sqI
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
      have h : Continuous fun q : (Vo n × I) × I =>
          (Sum.inr (q.1.1, sqI q.2 q.1.2) : V n ⊕ (Vo n × I)) :=
        continuous_inr.comp ((continuous_fst.comp continuous_fst).prodMk hs)
      exact h

/-- **The squeeze is jointly continuous.** -/
theorem continuous_sqC : Continuous fun p : MCone (iota n) × I => sqC p.2 p.1 := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id (isQuotientMap_quot_mk (r := StableAdams.SimplicialSpaceRealization.MRel (iota n))) _ ?_
  exact continuous_quot_mk.comp continuous_sqGen

theorem rad_sqC (t : I) (x : MCone (iota n)) : rad (sqC t x) = sqI t (rad x) := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩
  · exact (sqI_zero_right t).symm
  · exact (sqI_one t).symm
  · rfl

lemma cvec_mcA (a : V n) : cvec (Quot.mk (StableAdams.SimplicialSpaceRealization.MRel (iota n)) (.inr (.inl a))) = a := by
  show (((1 : I) : ℝ) : ℂ) • finPt ((a : OnePoint (V n))) = a
  simp

lemma cvec_mcU (u : Vo n) (τ : I) (hτ : (τ : ℝ) ≠ 0) :
    cvec (Quot.mk (StableAdams.SimplicialSpaceRealization.MRel (iota n)) (.inr (.inr (u, τ)))) = u := by
  show ((τ : ℝ) : ℂ) • finPt (hU (u, τ)) = u
  rw [show hU (u, τ) = ↑(((τ : ℝ)⁻¹ : ℂ) • (u : V n)) from ite_eq_right_iff.2 fun h => absurd h hτ, finPt_coe,
    smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hτ, Complex.ofReal_one, one_smul]

theorem cvec_sqC (t : I) (x : MCone (iota n)) (h : (rad (sqC t x) : ℝ) ≠ 0) : cvec (sqC t x) = cvec x := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩
  · rfl
  · rfl
  · have h' : ((sqI t τ : I) : ℝ) ≠ 0 := h
    have hτ : (τ : ℝ) ≠ 0 := fun h0 => h' (by rw [show τ = 0 from Subtype.ext h0, sqI_zero_right]; rfl)
    exact (cvec_mcU u _ h').trans (cvec_mcU u τ hτ).symm

/-- **Points of positive radius are determined by radius and cone vector.** -/
theorem mc_ext {x y : MCone (iota n)} (hr : rad x = rad y) (hc : cvec x = cvec y) (h0 : (rad x : ℝ) ≠ 0) :
    x = y := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  rcases a with _ | a | ⟨u, τ⟩ <;> rcases b with _ | b | ⟨u', τ'⟩
  · rfl
  · exact absurd rfl h0
  · exact absurd rfl h0
  · exact absurd (congrArg Subtype.val (show (1 : I) = 0 from hr)) (by norm_num)
  · have hab : a = b := (cvec_mcA a).symm.trans (hc.trans (cvec_mcA b))
    rw [hab]
  · have h1 : τ' = 1 := (show (1 : I) = τ' from hr).symm
    subst h1
    have hab : a = (u' : V n) := (cvec_mcA a).symm.trans (hc.trans (cvec_mcU u' 1 one_ne_zero))
    subst hab
    exact (Quot.sound (StableAdams.SimplicialSpaceRealization.MRel.one u')).symm
  · exact absurd (congrArg Subtype.val (show τ = 0 from hr)) h0
  · have h1 : τ = 1 := hr
    subst h1
    have hab : (u : V n) = b := (cvec_mcU u 1 one_ne_zero).symm.trans (hc.trans (cvec_mcA b))
    subst hab
    exact Quot.sound (StableAdams.SimplicialSpaceRealization.MRel.one u)
  · have h1 : τ = τ' := hr
    subst h1
    have h' : (τ : ℝ) ≠ 0 := h0
    have huu : (u : V n) = u' := (cvec_mcU u τ h').symm.trans (hc.trans (cvec_mcU u' τ h'))
    rw [Subtype.ext huu]

variable {i j : ℕ}

lemma coe_min_I (x y : I) : ((min x y : I) : ℝ) = min (x : ℝ) (y : ℝ) := (Subtype.mono_coe _).map_min

/-- **The squeeze commutes with every (minimum radius, concatenated vector) tensor.** -/
theorem sqC_tens {p q : ℕ} (t : I) {a a' : MCone (iota p)} {b b' : MCone (iota q)} {c c' : MCone (iota (p + q))}
    (ha : a' = sqC t a) (hb : b' = sqC t b)
    (hcr : (rad c : ℝ) = min (rad a : ℝ) (rad b)) (hcv : (rad a : ℝ) ≠ 0 → (rad b : ℝ) ≠ 0 →
      cvec c = Fin.append (cvec a) (cvec b))
    (hcr' : (rad c' : ℝ) = min (rad a' : ℝ) (rad b')) (hcv' : (rad a' : ℝ) ≠ 0 → (rad b' : ℝ) ≠ 0 →
      cvec c' = Fin.append (cvec a') (cvec b')) :
    sqC t c = c' := by
  subst ha hb
  have hc : rad c = min (rad a) (rad b) := Subtype.ext (hcr.trans (coe_min_I _ _).symm)
  have hc' : rad c' = min (sqI t (rad a)) (sqI t (rad b)) := by
    refine Subtype.ext (hcr'.trans ?_)
    rw [rad_sqC, rad_sqC, coe_min_I]
  have hr : rad (sqC t c) = rad c' := by rw [rad_sqC, hc, hc', sqI_min]
  by_cases h0 : (rad (sqC t c) : ℝ) = 0
  · exact (mcone_eq_base_of_rad _ h0).trans (mcone_eq_base_of_rad c' (by rw [← hr]; exact h0)).symm
  · have hpos : (0 : ℝ) < sqI t (min (rad a) (rad b)) := by
      have := lt_of_le_of_ne (rad (sqC t c)).2.1 (Ne.symm h0)
      rwa [rad_sqC, hc] at this
    have hsa : (sqI t (rad a) : ℝ) ≠ 0 := (lt_of_lt_of_le hpos (sqI_mono t (min_le_left _ _))).ne'
    have hsb : (sqI t (rad b) : ℝ) ≠ 0 := (lt_of_lt_of_le hpos (sqI_mono t (min_le_right _ _))).ne'
    have ha0 : (rad a : ℝ) ≠ 0 := fun h => hsa (by rw [show rad a = 0 from Subtype.ext h, sqI_zero_right]; rfl)
    have hb0 : (rad b : ℝ) ≠ 0 := fun h => hsb (by rw [show rad b = 0 from Subtype.ext h, sqI_zero_right]; rfl)
    have hsa' : (rad (sqC t a) : ℝ) ≠ 0 := by rw [rad_sqC]; exact hsa
    have hsb' : (rad (sqC t b) : ℝ) ≠ 0 := by rw [rad_sqC]; exact hsb
    refine mc_ext hr ?_ h0
    rw [cvec_sqC t _ h0, hcv ha0 hb0, hcv' hsa' hsb', cvec_sqC t _ hsa', cvec_sqC t _ hsb']

/-- **The squeeze commutes with the actual realized tensor.** -/
theorem sqC_xrMC_tXR (t : I) (X : dglBlock.Xr (i + 1)) (Y : dglBlock.Xr (j + 1)) :
    sqC t (xrMC (i + 1 + j) (dglBlock.tXR (i + 1) (j + 1) X Y)) =
      xrMC (i + 1 + j) (dglBlock.tXR (i + 1) (j + 1) ((xrMC i).symm (sqC t (xrMC i X)))
        ((xrMC j).symm (sqC t (xrMC j Y)))) := by
  have eX : xrMC i ((xrMC i).symm (sqC t (xrMC i X))) = sqC t (xrMC i X) := (xrMC i).apply_symm_apply _
  have eY : xrMC j ((xrMC j).symm (sqC t (xrMC j Y))) = sqC t (xrMC j Y) := (xrMC j).apply_symm_apply _
  exact sqC_tens (p := i + 1) (q := j + 1) t eX eY (rad_xrMC_tXR X Y) (cvec_xrMC_tXR X Y) (rad_xrMC_tXR _ _)
    (cvec_xrMC_tXR _ _)


theorem sqC_coneLin (t : I) (g : (V n) ≃L[ℂ] (V n)) (x : MCone (iota n)) :
    sqC t (coneLin g x) = coneLin g (sqC t x) := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩ <;> rfl

theorem sqC_zero (x : MCone (iota n)) : sqC 0 x = x := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩
  · rfl
  · rfl
  · exact congrArg (fun τ' => (Quot.mk (StableAdams.SimplicialSpaceRealization.MRel (iota n)) (Sum.inr (Sum.inr (u, τ'))) :
      MCone (iota n))) (sqI_zero_left τ)

/-! ### The squeeze of the object -/

theorem xrMC_symm_cancel {k : ℕ} (z : MCone (iota (k + 1))) : xrMC k ((xrMC k).symm z) = z :=
  (xrMC k).apply_symm_apply z

/-- The squeeze of a block string. -/
def sqS {k : ℕ} {d : Fin k → ℕ} (t : I) (x : BStr d) : BStr d := fun b => sqC t (x b)

theorem sqS_smul {k : ℕ} {d : Fin k → ℕ} (t : I) (g : (BGL d)ᵐᵒᵖ) (x : BStr d) : sqS t (g • x) = g • sqS t x :=
  funext fun b => sqC_coneLin t _ (x b)

theorem sqS_fuse2 {k : ℕ} {e : Fin (k + 2) → ℕ} (t : I) (x : BStr fun b => e b + 1) :
    sqS t (fuse2Str x) = fuse2Str (sqS t x) := by
  funext b
  refine Fin.cases ?_ (fun j => ?_) b
  · show sqC t (xrMC (e 0 + 1 + e 1) (dglBlock.tXR (e 0 + 1) (e 1 + 1) ((xrMC (e 0)).symm (x 0))
        ((xrMC (e 1)).symm (x 1)))) =
      xrMC (e 0 + 1 + e 1) (dglBlock.tXR (e 0 + 1) (e 1 + 1) ((xrMC (e 0)).symm (sqC t (x 0)))
        ((xrMC (e 1)).symm (sqC t (x 1))))
    exact (sqC_xrMC_tXR t _ _).trans (by rw [xrMC_symm_cancel, xrMC_symm_cancel])
  · rfl

theorem sqS_zero {k : ℕ} {d : Fin k → ℕ} (x : BStr d) : sqS 0 x = x := funext fun b => sqC_zero (x b)

variable {M : ℕ}

/-- The squeeze on the positive pre-space. -/
def sqP (t : I) (p : PreP M) : PreP M := ⟨p.1, ((p.2.1.1, sqS t p.2.1.2), p.2.2)⟩

theorem sqP_zero (p : PreP M) : sqP 0 p = p := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  show (⟨c, ((u, sqS 0 x), s)⟩ : PreP M) = ⟨c, ((u, x), s)⟩
  rw [sqS_zero]

theorem zRelP_sqP (t : I) {p q : PreP M} (r : ZRelP M p q) : ZRelP M (sqP t p) (sqP t q) := by
  cases r with
  | block c u h x s =>
    show ZRelP M ⟨c, ((u * reindexG (epsP c).symm (h : GL (Lam (fun b => c.2.1 b + 1)) ℂ),
      sqS t ((op (projHom _ h) : (BGL (fun b => c.2.1 b + 1))ᵐᵒᵖ) • x)), s)⟩ ⟨c, ((u, sqS t x), s)⟩
    rw [sqS_smul]
    exact ZRelP.block c u h (sqS t x) s
  | relabel n e hM ρ u x s => exact ZRelP.relabel n e hM ρ u (sqS t x) s
  | fuse n e hM u x s hC =>
    show ZRelP M ⟨⟨n, fuse2E e, (gradeN_fuse2 n e).trans hM⟩, ((u, sqS t (fuse2Str x)), fuse2Par s)⟩
      ⟨⟨n + 1, e, hM⟩, ((u, sqS t x), s)⟩
    rw [sqS_fuse2]
    exact ZRelP.fuse n e hM u (sqS t x) s hC

theorem tipP_sqP (t : I) {p : PreP M} (h : tipP p) : tipP (sqP t p) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  show ((rad (sqC t (p.2.1.2 j)) : I) : ℝ) = 0
  rw [rad_sqC, show rad (p.2.1.2 j) = 0 from Subtype.ext hj, sqI_zero_right]
  rfl

theorem zRelB_sqP (t : I) {p q : PreP M} (r : ZRelB M p q) : ZRelB M (sqP t p) (sqP t q) := by
  rcases r with r | ⟨h₁, h₂⟩
  · exact Or.inl (zRelP_sqP t r)
  · exact Or.inr ⟨tipP_sqP t h₁, tipP_sqP t h₂⟩

/-- The squeeze on the pointed object. -/
def sqB (t : I) : ZQB M → ZQB M := Quot.map (sqP t) fun _ _ r => zRelB_sqP t r

/-- The squeeze on a k-ified stratum. -/
def stratSq (c : CompP M) (p : KSpace (Strat c) × I) : KSpace (Strat c) :=
  (show Strat c from (((show Strat c from p.1).1.1, sqS p.2 (show Strat c from p.1).1.2), (show Strat c from p.1).2))

theorem continuous_stratSq (c : CompP M) : Continuous (stratSq c) := by
  have : UCompactlyGeneratedSpace.{0} (KSpace (Strat c) × I) := StableAdams.ArithmeticFractureSquare.compactlyGeneratedSpace_prod
  refine continuous_toKSpace (W := KSpace (Strat c) × I) (Y := Strat c)
    (fun p => (((show Strat c from p.1).1.1, sqS p.2 (show Strat c from p.1).1.2), (show Strat c from p.1).2)) ?_
  have h1 : Continuous fun p : KSpace (Strat c) × I => (show Strat c from p.1) :=
    continuous_kspace_val.comp continuous_fst
  have hS : Continuous fun p : KSpace (Strat c) × I => sqS p.2 (show Strat c from p.1).1.2 := by
    refine continuous_pi fun b => ?_
    have hc := continuous_sqC (n := c.2.1 b + 1)
    have hin : Continuous fun p : KSpace (Strat c) × I => ((show Strat c from p.1).1.2 b, p.2) :=
      ((continuous_apply b).comp (continuous_snd.comp (continuous_fst.comp h1))).prodMk continuous_snd
    exact (hc.comp hin).congr fun p => rfl
  exact ((continuous_fst.comp (continuous_fst.comp h1)).prodMk hS).prodMk (continuous_snd.comp h1)

/-- The squeeze on the disjoint union of the strata. -/
def sigSq (p : Σ c : CompP M, KSpace (Strat c) × I) : PreK M := ⟨p.1, stratSq p.1 p.2⟩

theorem continuous_sigSq : Continuous (sigSq (M := M)) :=
  continuous_sigma fun c => continuous_sigmaMk.comp (continuous_stratSq c)

/-- The distribution of the strata over the product with `I`. -/
def sdI (M : ℕ) : PreK M × I ≃ₜ Σ c : CompP M, KSpace (Strat c) × I :=
  Homeomorph.sigmaProdDistrib (X := fun c : CompP M => KSpace (Strat c)) (Y := I)

/-- The squeeze on the topological pointed object. -/
def sqK (z : ZK M) (t : I) : ZK M := sqB t (show ZQB M from z)

theorem sqK_mkK (q : PreK M) (t : I) : sqK (mkK q) t = mkK (sigSq (sdI M (q, t))) := by
  obtain ⟨c, x⟩ := q
  rfl

theorem continuous_sqK : Continuous fun p : ZK M × I => sqK p.1 p.2 := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id isQuotientMap_mkK _ ?_
  have h : Continuous fun p : PreK M × I => mkK (sigSq (sdI M p)) :=
    continuous_mkK.comp (continuous_sigSq.comp (sdI M).continuous)
  exact h.congr fun p => (sqK_mkK p.1 p.2).symm

theorem continuous_sqK_left (t : I) : Continuous fun z : ZK M => sqK z t := by
  have h := continuous_sqK (M := M)
  exact (h.comp (continuous_id.prodMk (continuous_const (y := t)))).congr fun z => rfl

/-- **The squeeze on the Hausdorff object.** -/
def sqT (w : ZT M) (t : I) : ZT M := T2Quotient.lift (continuous_tM.comp (continuous_sqK_left t)) w

theorem sqT_tM (z : ZK M) (t : I) : sqT (tM z) t = tM (sqK z t) := rfl

theorem continuous_sqT : Continuous fun p : ZT M × I => sqT p.1 p.2 := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id isQuotientMap_tM _ ?_
  exact (continuous_tM.comp continuous_sqK).congr fun p => (sqT_tM p.1 p.2).symm

/-! ### The minimal radius -/

/-- The minimal block radius of a string. -/
def mradS {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BStr d) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun b => (rad (x b) : ℝ)

theorem mradS_nonneg {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BStr d) : 0 ≤ mradS x :=
  Finset.le_inf' _ _ fun b _ => (rad (x b)).2.1

theorem mradS_le {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BStr d) (b : Fin (k + 1)) : mradS x ≤ rad (x b) :=
  Finset.inf'_le _ (Finset.mem_univ b)

theorem exists_mradS {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BStr d) : ∃ b, mradS x = rad (x b) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (k + 1))) fun b => (rad (x b) : ℝ)
  exact ⟨b, hb⟩

theorem mradS_congr {k : ℕ} {d : Fin (k + 1) → ℕ} {x y : BStr d} (h : ∀ b, rad (x b) = rad (y b)) :
    mradS x = mradS y :=
  Finset.inf'_congr _ rfl fun b _ => congrArg Subtype.val (h b)

theorem mradS_perm {k : ℕ} {e : Fin (k + 1) → ℕ} (ρ : Equiv.Perm (Fin (k + 1))) (x : BStr fun b => e b + 1) :
    mradS (d := fun b => e (ρ b) + 1) (fun b => x (ρ b)) = mradS x := by
  refine le_antisymm (Finset.le_inf' _ _ fun b _ => ?_) (Finset.le_inf' _ _ fun b _ => mradS_le x (ρ b))
  have key : ∀ c, c = b → (rad (x c) : ℝ) = rad (x b) := by rintro c rfl; rfl
  exact (mradS_le (d := fun b => e (ρ b) + 1) (fun b => x (ρ b)) (ρ.symm b)).trans_eq (key _ (ρ.apply_symm_apply b))

theorem rad_fuse2Str_zero {k : ℕ} {e : Fin (k + 2) → ℕ} (x : BStr fun b => e b + 1) :
    (rad (fuse2Str x 0) : ℝ) = min (rad (x 0) : ℝ) (rad (x 1)) := by
  have h := rad_xrMC_tXR ((xrMC (e 0)).symm (x 0)) ((xrMC (e 1)).symm (x 1))
  rw [xrMC_symm_cancel, xrMC_symm_cancel] at h
  exact h

theorem mradS_fuse2 {k : ℕ} {e : Fin (k + 2) → ℕ} (x : BStr fun b => e b + 1) :
    mradS (fuse2Str x) = mradS x := by
  refine le_antisymm (Finset.le_inf' _ _ fun b _ => ?_) (Finset.le_inf' _ _ fun b _ => ?_)
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' => ?_) j) b
    · exact (mradS_le _ 0).trans ((rad_fuse2Str_zero x).trans_le (min_le_left _ _))
    · exact (mradS_le _ 0).trans ((rad_fuse2Str_zero x).trans_le (min_le_right _ _))
    · exact mradS_le (fuse2Str x) j'.succ
  · refine Fin.cases ?_ (fun j => ?_) b
    · exact (le_min (mradS_le x 0) (mradS_le x 1)).trans_eq (rad_fuse2Str_zero x).symm
    · exact mradS_le x j.succ.succ

theorem tipP_iff {p : PreP M} : tipP p ↔ mradS p.2.1.2 = 0 := by
  constructor
  · rintro ⟨j, hj⟩
    exact le_antisymm ((mradS_le _ j).trans_eq hj) (mradS_nonneg _)
  · intro h
    obtain ⟨b, hb⟩ := exists_mradS p.2.1.2
    exact ⟨b, hb.symm.trans h⟩

/-- The zero-set function on the pre-space. -/
def uP (p : PreP M) : I := Set.projIcc 0 1 zero_le_one (2 * mradS p.2.1.2)

theorem uP_relP {p q : PreP M} (r : ZRelP M p q) : uP p = uP q := by
  cases r with
  | block c u h x s =>
    show Set.projIcc 0 1 zero_le_one (2 * mradS ((op (projHom _ h) : (BGL (fun b => c.2.1 b + 1))ᵐᵒᵖ) • x)) =
      Set.projIcc 0 1 zero_le_one (2 * mradS x)
    rw [mradS_congr (x := (op (projHom _ h) : (BGL (fun b => c.2.1 b + 1))ᵐᵒᵖ) • x) (y := x)
      fun b => rad_coneLin _ (x b)]
  | relabel n e hM ρ u x s =>
    show Set.projIcc 0 1 zero_le_one (2 * mradS (d := fun b => e (ρ b) + 1) (fun b => x (ρ b))) =
      Set.projIcc 0 1 zero_le_one (2 * mradS x)
    rw [mradS_perm]
  | fuse n e hM u x s hC =>
    show Set.projIcc 0 1 zero_le_one (2 * mradS (fuse2Str x)) = Set.projIcc 0 1 zero_le_one (2 * mradS x)
    rw [mradS_fuse2]

theorem uP_tip {p : PreP M} (h : tipP p) : uP p = 0 := by
  show Set.projIcc 0 1 zero_le_one (2 * mradS p.2.1.2) = 0
  rw [tipP_iff.1 h, mul_zero]
  exact Set.projIcc_left zero_le_one

theorem tipP_of_uP {p : PreP M} (h : uP p = 0) : tipP p := by
  refine tipP_iff.2 (le_antisymm ?_ (mradS_nonneg _))
  have h' := (Set.projIcc_eq_left zero_lt_one).1 h
  linarith

/-- The zero-set function on the pointed object. -/
def uB : ZQB M → I := Quot.lift uP fun _ _ r => r.elim uP_relP fun h => (uP_tip h.1).trans (uP_tip h.2).symm

theorem continuous_uStrat (c : CompP M) : Continuous fun q : Strat c => Set.projIcc (0 : ℝ) 1 zero_le_one
    (2 * mradS q.1.2) := by
  have h : Continuous fun q : Strat c => mradS q.1.2 := by
    unfold mradS
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun b _ => continuous_subtype_val.comp
      (rad.continuous.comp ((continuous_apply b).comp (continuous_snd.comp continuous_fst)))
  exact continuous_projIcc.comp (continuous_const.mul h)

/-- The zero-set function on the topological pointed object. -/
def uK (z : ZK M) : I := uB (show ZQB M from z)

theorem continuous_uK : Continuous (uK (M := M)) := by
  refine continuous_coinduced_dom.2 ?_
  refine continuous_sigma fun c => ?_
  exact (continuous_uStrat c).comp continuous_kspace_val

/-- **The zero-set function on the Hausdorff object.** -/
def uT : ZT M → I := T2Quotient.lift continuous_uK

theorem continuous_uT : Continuous (uT (M := M)) := T2Quotient.continuous_lift _

theorem coe_uP (p : PreP M) : (uP p : ℝ) = max 0 (min 1 (2 * mradS p.2.1.2)) := Set.coe_projIcc _ _ _ _

/-! ### Regular NDR data for the basepoint -/

/-- **Regular NDR data for the basepoint of the Hausdorff face-fusion object.** -/
def ndrT (M : ℕ) : StableAdams.ArithmeticFractureSquare.NDR.NDRPair ({ptT M} : Set (ZT M)) where
  u := ⟨uT, continuous_uT⟩
  h := ⟨fun p => sqT p.1 p.2, continuous_sqT⟩
  preimage_zero := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk]
    constructor
    · intro hw
      induction w using T2Quotient.inductionOn with
      | h z =>
        obtain ⟨p, rfl⟩ := Quot.exists_rep (show ZQB M from z)
        exact congrArg tM (ptB_eq (tipP_of_uP hw))
    · rintro rfl
      exact uP_tip (tipP_tipRep M)
  h_zero w := by
    induction w using T2Quotient.inductionOn with
    | h z =>
      obtain ⟨p, rfl⟩ := Quot.exists_rep (show ZQB M from z)
      exact congrArg (fun q => tM (show ZK M from (Quot.mk _ q : ZQB M))) (sqP_zero p)
  h_fix a ha t := by
    rw [Set.mem_singleton_iff.1 ha]
    exact congrArg tM (ptB_eq (tipP_sqP t (tipP_tipRep M)))
  h_mem w t hu ht := by
    simp only [ContinuousMap.coe_mk] at hu ht ⊢
    rw [Set.mem_singleton_iff]
    induction w using T2Quotient.inductionOn with
    | h z =>
      obtain ⟨p, rfl⟩ := Quot.exists_rep (show ZQB M from z)
      have hu' : (uP p : ℝ) < 1 := hu
      have ht' : (uP p : ℝ) ≤ t := ht
      rw [coe_uP] at hu' ht'
      have hlt : min 1 (2 * mradS p.2.1.2) < 1 := lt_of_le_of_lt (le_max_right _ _) hu'
      have hm : min 1 (2 * mradS p.2.1.2) = 2 * mradS p.2.1.2 := by
        rcases min_choice (1 : ℝ) (2 * mradS p.2.1.2) with h | h
        · rw [h] at hlt; exact absurd hlt (lt_irrefl 1)
        · exact h
      have h2 : 2 * mradS p.2.1.2 ≤ t := by
        rw [← hm]; exact (le_max_right _ _).trans ht'
      obtain ⟨b, hb⟩ := exists_mradS p.2.1.2
      refine congrArg tM (ptB_eq (p := sqP t p) ⟨b, ?_⟩)
      show ((rad (sqC t (p.2.1.2 b)) : I) : ℝ) = 0
      rw [rad_sqC, sqI_eq_zero (by rw [← hb]; exact h2)]
      rfl

/-- **The basepoint of the Hausdorff face-fusion object is a closed point cofibration.** -/
theorem pointHEP_ptT (M : ℕ) : PointHEP.{0} (ZT M) (ptT M) := PointHEP.of_ndr (ndrT M)

/-- **The basepoint of the Hausdorff face-fusion object has the k-ified HEP.** -/
theorem hasHEPk_ptT (M : ℕ) : HasHEPk ({ptT M} : Set (ZT M)) := hasHEPk_of_pointHEP (pointHEP_ptT M)

end StableAdams.ArithmeticFractureSquare.Coherent
