module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.BasepointCofibration
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.ResolutionComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.ConeProductHom
public import StableAdams.Topology.Compactness.CompactlyGenerated.ProdLocallyCompact
public import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
public import StableAdams.Topology.Homotopy.Cube.UnitInterval
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The leg `a` out of the face-fusion object is a sectionwise equivalence

The cube-parameter scaling `s ↦ (1 - t) s` respects the three face-fusion moves (`collapsedOn_smul`), hence is a
homotopy on the Hausdorff object `ZT M`; at `t = 1` the parameter is collapsed, the fusion move applies repeatedly
(`tensN_fuse2`) and every string is the single block of its iterated tensor, whose frame is absorbed by one
block move. So the single-block section `ιT` is a homotopy inverse of `aT`.

* `scP`, `zRelB_scP`, `scB`, `scK`, `continuous_scK`, `scT`, `continuous_scT`, `scT_zero`: the scaling homotopy;
* `single`, **`fuseAll`**, **`single_frame`**, `ιT`, `continuous_ιT`, **`scT_one`**, `aT_ιT`;
* **`aHE : ZT M ≃ₕ 𝒟_{M+1}`**, `aHEY`, **`isEquiv_aRigY`**.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.Graded CategoryTheory unitInterval MulOpposite Set GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates Matrix StableAdams.PolarDeformationRetraction
open StableAdams.SimplicialSpaceRealization (MCone mcBase)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {M : ℕ}

/-! ### The scaling homotopy -/

/-- The cube-parameter scaling at time `t`. -/
def scP (t : I) (p : PreP M) : PreP M := ⟨p.1, (p.2.1, fun j k => unitInterval.symm t * p.2.2 j k)⟩

theorem zRelP_scP (t : I) {p q : PreP M} (r : ZRelP M p q) : ZRelP M (scP t p) (scP t q) := by
  cases r with
  | block c u h x s => exact ZRelP.block c u h x (fun j k => unitInterval.symm t * s j k)
  | relabel n e hM ρ u x s => exact ZRelP.relabel n e hM ρ u x (fun j k => unitInterval.symm t * s j k)
  | fuse n e hM u x s hC =>
    exact ZRelP.fuse n e hM u x (fun j k => unitInterval.symm t * s j k) (collapsedOn_smul hC _)

theorem zRelB_scP (t : I) {p q : PreP M} (r : ZRelB M p q) : ZRelB M (scP t p) (scP t q) := by
  rcases r with r | ⟨h₁, h₂⟩
  · exact Or.inl (zRelP_scP t r)
  · exact Or.inr ⟨h₁, h₂⟩

def scB (t : I) : ZQB M → ZQB M := Quot.map (scP t) fun _ _ r => zRelB_scP t r

def stratSc (c : CompP M) (p : KSpace (Strat c) × I) : KSpace (Strat c) :=
  (show Strat c from ((show Strat c from p.1).1, fun j k => unitInterval.symm p.2 * (show Strat c from p.1).2 j k))

theorem continuous_stratSc (c : CompP M) : Continuous (stratSc c) := by
  have : UCompactlyGeneratedSpace.{0} (KSpace (Strat c) × I) := StableAdams.ArithmeticFractureSquare.compactlyGeneratedSpace_prod
  refine continuous_toKSpace (W := KSpace (Strat c) × I) (Y := Strat c)
    (fun p => ((show Strat c from p.1).1, fun j k => unitInterval.symm p.2 * (show Strat c from p.1).2 j k)) ?_
  have h1 : Continuous fun p : KSpace (Strat c) × I => (show Strat c from p.1) :=
    continuous_kspace_val.comp continuous_fst
  refine (continuous_fst.comp h1).prodMk (continuous_pi fun j => continuous_pi fun k => ?_)
  exact (unitInterval.continuous_symm.comp continuous_snd).mul
    ((continuous_apply k).comp ((continuous_apply j).comp (continuous_snd.comp h1)))

def sigSc (p : Σ c : CompP M, KSpace (Strat c) × I) : PreK M := ⟨p.1, stratSc p.1 p.2⟩

theorem continuous_sigSc : Continuous (sigSc (M := M)) :=
  continuous_sigma fun c => continuous_sigmaMk.comp (continuous_stratSc c)

def scK (z : ZK M) (t : I) : ZK M := scB t (show ZQB M from z)

theorem scK_mkK (q : PreK M) (t : I) : scK (mkK q) t = mkK (sigSc (sdI M (q, t))) := by
  obtain ⟨c, x⟩ := q
  rfl

theorem continuous_scK : Continuous fun p : ZK M × I => scK p.1 p.2 := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id isQuotientMap_mkK _ ?_
  have h : Continuous fun p : PreK M × I => mkK (sigSc (sdI M p)) :=
    continuous_mkK.comp (continuous_sigSc.comp (sdI M).continuous)
  exact h.congr fun p => (scK_mkK p.1 p.2).symm

theorem continuous_scK_left (t : I) : Continuous fun z : ZK M => scK z t := by
  have h := continuous_scK (M := M)
  exact (h.comp (continuous_id.prodMk (continuous_const (y := t)))).congr fun z => rfl

/-- **The scaling homotopy on the Hausdorff object.** -/
def scT (w : ZT M) (t : I) : ZT M := T2Quotient.lift (continuous_tM.comp (continuous_scK_left t)) w

theorem scT_tM (z : ZK M) (t : I) : scT (tM z) t = tM (scK z t) := rfl

theorem continuous_scT : Continuous fun p : ZT M × I => scT p.1 p.2 := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id isQuotientMap_tM _ ?_
  exact (continuous_tM.comp continuous_scK).congr fun p => (scT_tM p.1 p.2).symm

theorem scT_zero (w : ZT M) : scT w 0 = w := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    obtain ⟨p, rfl⟩ := Quot.exists_rep (show ZQB M from z)
    obtain ⟨c, ⟨u, x⟩, s⟩ := p
    show tM (show ZK M from (Quot.mk _ (⟨c, ((u, x), fun j k => unitInterval.symm 0 * s j k)⟩ : PreP M) : ZQB M)) = _
    simp only [unitInterval.symm_zero, one_mul]
    rfl

/-! ### Iterated fusion and the single-block section -/

/-- The single-block composition. -/
def sc0 (M : ℕ) : CompP M := ⟨0, fun _ => M, rfl⟩

/-- The single-block point of a realized object with a frame. -/
def single (M : ℕ) (X : dglBlock.Xr (M + 1)) (u : GL (Fin (M + 1)) ℂ) : PreP M :=
  ⟨sc0 M, ((u, fun _ => xrMC M X), fun _ _ => 0)⟩

theorem fuse2Str_symm {n : ℕ} {e : Fin (n + 2) → ℕ} (x : BStr fun b => e b + 1) :
    (fun b => (xrMC (fuse2E e b)).symm (fuse2Str x b)) = fuse2X (fun b => (xrMC (e b)).symm (x b)) := by
  funext b
  refine Fin.cases ?_ (fun j => ?_) b
  · show (xrMC (e 0 + 1 + e 1)).symm (xrMC (e 0 + 1 + e 1) (dglBlock.tXR (e 0 + 1) (e 1 + 1) _ _)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · rfl

/-- **A collapsed string is the single block of its iterated tensor.** -/
theorem fuseAll : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (hM : gradeN n e = M) (u : GL (Fin (M + 1)) ℂ)
    (x : BStr fun b => e b + 1),
    (Quot.mk _ (⟨⟨n, e, hM⟩, ((u, x), fun _ _ => 0)⟩ : PreP M) : ZQB M) =
      Quot.mk _ (single M (castXr hM (aStr n e x)) u)
  | 0, e, hM, u, x => by
    have he : e = fun _ => M := funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hM
    subst he
    refine congrArg (fun y => (Quot.mk _ (⟨sc0 M, ((u, y), fun _ _ => 0)⟩ : PreP M) : ZQB M)) ?_
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact (xrMC_symm_cancel (x 0)).symm
  | n + 1, e, hM, u, x => by
    have h1 : (Quot.mk _ (⟨⟨n + 1, e, hM⟩, ((u, x), fun _ _ => 0)⟩ : PreP M) : ZQB M) =
        Quot.mk _ (⟨⟨n, fuse2E e, (gradeN_fuse2 n e).trans hM⟩, ((u, fuse2Str x), fuse2Par fun _ _ => 0)⟩ : PreP M) :=
      (Quot.sound (show ZRelB M _ _ from Or.inl (ZRelP.fuse n e hM u x (fun _ _ => 0) (collapsedOn_zero _)))).symm
    refine h1.trans ((fuseAll n (fuse2E e) _ u (fuse2Str x)).trans ?_)
    have hx : HEq (aStr n (fuse2E e) (fuse2Str x)) (aStr (n + 1) e x) := by
      unfold aStr
      rw [fuse2Str_symm]
      exact (tensN_fuse2 n e _).symm
    rw [castXr_heq _ hM _ _ hx]

theorem epsP_single (k : Fin (M + 1)) : epsP (sc0 M) ⟨0, k⟩ = k :=
  ((epsP (sc0 M)).eq_symm_apply).1 rfl

/-- The whole frame group as the block group of a single block. -/
def hU (g : GL (Fin (M + 1)) ℂ) : blockH (fun _ : Fin 1 => M + 1) :=
  ⟨reindexG (epsP (sc0 M)) g,
    fun _ _ h => absurd (Subsingleton.elim _ _) h, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩

theorem reindex_hU (g : GL (Fin (M + 1)) ℂ) :
    reindexG (epsP (sc0 M)).symm ((hU g : blockH (fun _ : Fin 1 => M + 1)) :
      GL (Lam fun _ : Fin 1 => M + 1) ℂ) = g := by
  apply Units.ext
  funext i j
  show (g : Matrix _ _ ℂ) (epsP (sc0 M) ((epsP (sc0 M)).symm i)) (epsP (sc0 M) ((epsP (sc0 M)).symm j)) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem projHom_hU (g : GL (Fin (M + 1)) ℂ) : projHom _ (hU g) 0 = g := by
  apply Units.ext
  funext i j
  show (g : Matrix _ _ ℂ) (epsP (sc0 M) ⟨0, i⟩) (epsP (sc0 M) ⟨0, j⟩) = _
  rw [epsP_single, epsP_single]

/-- **The frame of a single block is absorbed by one block move.** -/
theorem single_frame (X : dglBlock.Xr (M + 1)) (u : GL (Fin (M + 1)) ℂ) :
    (Quot.mk _ (single M X u) : ZQB M) =
      Quot.mk _ (single M (dglBlock.actR (M + 1) X ((glPtMulEquiv (M + 1)).symm u⁻¹)) 1) := by
  have hb := ZRelP.block (sc0 M) u (hU u⁻¹) (fun _ => xrMC M X) (fun _ _ => 0)
  have hf : u * reindexG (epsP (sc0 M)).symm ((hU u⁻¹ : blockH (fun _ : Fin 1 => M + 1)) :
      GL (Lam fun _ : Fin 1 => M + 1) ℂ) = 1 :=
    (congrArg (u * ·) (reindex_hU u⁻¹)).trans (mul_inv_cancel u)
  have hy : ((op (projHom _ (hU u⁻¹)) : (BGL fun _ : Fin 1 => M + 1)ᵐᵒᵖ) •
      (show BStr (fun _ : Fin 1 => M + 1) from fun _ => xrMC M X)) =
      (show BStr (fun _ : Fin 1 => M + 1) from fun _ => xrMC M (dglBlock.actR (M + 1) X ((glPtMulEquiv (M + 1)).symm u⁻¹))) := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    show coneLin (rowLin (projHom _ (hU u⁻¹) 0)) (xrMC M X) = _
    refine (coneLin_rowLin _ (xrMC M X)).trans ?_
    exact (congrArg (fun g => mcLin g (xrMC M X)) (projHom_hU u⁻¹)).trans
      ((congrArg (fun g => mcLin g (xrMC M X)) ((glPtMulEquiv (M + 1)).apply_symm_apply u⁻¹)).symm.trans
        (xrMC_actR M X _).symm)
  exact (Quot.sound (show ZRelB M _ _ from Or.inl hb)).symm.trans
    (congrArg₂ (fun f y => (Quot.mk _ (⟨sc0 M, ((f, y), fun _ _ => 0)⟩ : PreP M) : ZQB M)) hf hy)

/-- **The single-block section.** -/
def ιT (X : dglBlock.Xr (M + 1)) : ZT M := tM (show ZK M from (Quot.mk _ (single M X 1) : ZQB M))

theorem continuous_ιT : Continuous (ιT (M := M)) := by
  have : UCompactlyGeneratedSpace.{0} (dglBlock.Xr (M + 1)) := dDGL.cgX (M + 1)
  have hS : Continuous fun X : dglBlock.Xr (M + 1) =>
      (show KSpace (Strat (sc0 M)) from ((1, fun _ => xrMC M X), fun _ _ => 0)) := by
    refine continuous_toKSpace (W := dglBlock.Xr (M + 1)) (Y := Strat (sc0 M)) _ ?_
    exact (continuous_const.prodMk (continuous_pi fun _ => (xrMC M).continuous)).prodMk continuous_const
  exact continuous_tM.comp (continuous_mkK.comp (continuous_sigmaMk.comp hS))

theorem scP_one (p : PreP M) : scP 1 p = ⟨p.1, (p.2.1, fun _ _ => 0)⟩ := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  show (⟨c, ((u, x), fun j k => unitInterval.symm 1 * s j k)⟩ : PreP M) = ⟨c, ((u, x), fun _ _ => 0)⟩
  simp only [unitInterval.symm_one, zero_mul]

theorem scT_one_mk (p : PreP M) : scT (tM (show ZK M from (Quot.mk _ p : ZQB M))) 1 = ιT (aPre p) := by
  show tM (show ZK M from (Quot.mk _ (scP 1 p) : ZQB M)) = _
  rw [scP_one]
  obtain ⟨⟨n, e, hM⟩, ⟨u, x⟩, s⟩ := p
  refine congrArg tM ((fuseAll n e hM u x).trans ((single_frame _ u).trans ?_))
  show (Quot.mk _ (single M _ 1) : ZQB M) = Quot.mk _ (single M (castXr hM (dglBlock.actR _ (aStr n e x)
    ((glPtMulEquiv _).symm (reindexG (finCongr (congrArg (· + 1) hM)) u⁻¹)))) 1)
  rw [castXr_actR]

/-- **At time `1` the scaling homotopy is `ιT ∘ aT`.** -/
theorem scT_one (w : ZT M) : scT w 1 = ιT (aT w) := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    obtain ⟨p, rfl⟩ := Quot.exists_rep (show ZQB M from z)
    exact scT_one_mk p

theorem aT_ιT (X : dglBlock.Xr (M + 1)) : aT (ιT X) = X := by
  show castXr (sc0 M).2.2 (dglBlock.actR _ (aStr 0 (fun _ => M) (fun _ => xrMC M X)) (aLab (sc0 M) 1)) = X
  rw [aLab_one]
  exact (congrArg (castXr (sc0 M).2.2) (BlockPres.actR_one _ _)).trans ((xrMC M).symm_apply_apply X)

set_option maxHeartbeats 800000 in
/-- **`aT` is a homotopy equivalence** with homotopy inverse the single-block section. -/
def aHE (M : ℕ) : ContinuousMap.HomotopyEquiv (ZT M) (dglBlock.Xr (M + 1)) where
  toFun := ⟨aT, continuous_aT⟩
  invFun := ⟨ιT, continuous_ιT⟩
  left_inv := by
    refine ⟨⟨⟨fun p => scT p.2 (unitInterval.symm p.1), ?_⟩, fun w => ?_, fun w => ?_⟩⟩
    · exact continuous_scT.comp (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
    · exact (congrArg (scT w) unitInterval.symm_zero).trans (scT_one w)
    · exact (congrArg (scT w) unitInterval.symm_one).trans (scT_zero w)
  right_inv := by
    refine ContinuousMap.Homotopic.refl _ |>.trans ?_
    rw [show (⟨aT, continuous_aT⟩ : C(ZT M, dglBlock.Xr (M + 1))).comp ⟨ιT, continuous_ιT⟩ = ContinuousMap.id _ from
      ContinuousMap.ext aT_ιT]

end StableAdams.ArithmeticFractureSquare.Coherent
