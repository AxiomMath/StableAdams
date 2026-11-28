module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.PathObject
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.CircleRestriction
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.TrivialBundle
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.DeloopingSquare

@[expose] public section

/-!
# The path squares of a reduced `𝒟`-diagram

For the simplicial finite pointed sets `P = Δ[1]` (pointed at the constant map `0`) and
`S¹ = Δ[1]/∂Δ[1]` of `SegalSpectrification.SegalPath`:

* `suppMono_pathObj`, `suppMono_pathProj`: the maps `P(θ)` and the quotient `P_q → S¹_q` are
  monotone on their support, so identity-labelled operators compose along them;
* for a `D`-algebra `Y` (a reduced `𝒟`-diagram) and `θ : q ⟶ q'` in `Δᵒᵖ`, the strict square
  `Y(P_q) → Y(P_q')` over `Y(S¹_q) → Y(S¹_q')` of identity-labelled actions (`sqW`), and the
  proposition `PSq Y θ` that it is homotopy cartesian;
* **`psq_iff_of_diagWeak`**: `PSq` is invariant under objectwise weak maps of `D`-algebras.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp
open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification (SuppMono pairwise_fibL pairwise_blk_one fibL_comp_of_suppMono idLab idLab_map idLab_comp idLab_id cnt_mono suppMono_circle circLab)
open StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence (weak_of_hc_id derivedFibre_cancel pt0 const_app_zero fibIncl weak_of_fibrewise
  isPullback_whiskerLeft_snd hc_of_fibrewise)

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalPath
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.PtSSet

attribute [local instance] KanQuillen.modelCategory

/-! ### Monotonicity on the support -/

lemma pathObj_map_ne_zero {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : Fin (K.unop.len + 1 + 1))
    (hx : (pathObj.map θ).toFun x ≠ 0) :
    ∃ z : Fin (K.unop.len + 1), x = z.succ ∧
      ∃ h : Circle.cnt θ.unop.toOrderHom z < L.unop.len + 1,
        (pathObj.map θ).toFun x = (⟨Circle.cnt θ.unop.toOrderHom z, h⟩ : Fin (L.unop.len + 1)).succ := by
  induction x using Fin.cases with
  | zero => exact absurd (pathObj.map θ).map_zero hx
  | succ z =>
  refine ⟨z, rfl, ?_⟩
  have hmono := θ.unop.toOrderHom.monotone
  rw [pathObj_map_toFun, decM_succ, encM] at hx ⊢
  by_cases h : (θ.unop.toOrderHom (Fin.last _)).val < z.val
  · exact absurd (ite_eq_left (show ((Circle.uncut z).comp θ.unop.toOrderHom) (Fin.last _) = 0 from
      ite_eq_left h)) hx
  · have h0 : ¬ (((Circle.uncut z).comp θ.unop.toOrderHom) (Fin.last _) = 0) := by
      change ¬ ((if (θ.unop.toOrderHom (Fin.last _)).val < z.val then (0 : Fin 2) else 1) = 0)
      simp only [h, ↓reduceIte]
      decide
    have c : Circle.cnt θ.unop.toOrderHom z < L.unop.len + 1 := by
      have := (Circle.lt_iff_lt_cnt hmono z (Fin.last _)).not.1 h
      simp only [Fin.val_last, not_lt] at this
      omega
    refine ⟨c, ?_⟩
    rw [ite_eq_right h0, Circle.act_comp_uncut]
    unfold Circle.act
    rw [dite_eq_left c]

/-- **`P(θ)` is monotone on its support.** -/
theorem suppMono_pathObj {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : SuppMono (pathObj.map θ) := by
  intro x x' hx hx' hxx'
  obtain ⟨z, hz, c, e⟩ := pathObj_map_ne_zero θ x hx
  obtain ⟨z', hz', c', e'⟩ := pathObj_map_ne_zero θ x' hx'
  rw [e, e']
  refine Fin.le_def.2 ?_
  change Circle.cnt θ.unop.toOrderHom z + 1 ≤ Circle.cnt θ.unop.toOrderHom z' + 1
  refine Nat.succ_le_succ (cnt_mono _ ?_)
  have h1 : x.val = z.val + 1 := by rw [hz]; rfl
  have h2 : x'.val = z'.val + 1 := by rw [hz']; rfl
  have h3 : x.val ≤ x'.val := hxx'
  exact Fin.le_def.2 (by omega)

/-- **The quotient `P_q → S¹_q` is monotone on its support.** -/
theorem suppMono_pathProj (K : SimplexCategoryᵒᵖ) : SuppMono (pathProj.app K) := by
  intro x x' hx hx' hxx'
  induction x using Fin.cases with
  | zero => exact absurd (pathProj_zero K) hx
  | succ z =>
  induction x' using Fin.cases with
  | zero => exact absurd (pathProj_zero K) hx'
  | succ z' =>
  erw [pathProj_succ, pathProj_succ]
  exact Fin.succ_le_succ_iff.1 hxx'

/-! ### The path square of a `D`-algebra -/

variable (Y : Dmonad.{u}.Algebra)

/-- `Y(X)` as a simplicial set. -/
abbrev ev (X : FinPt) : SSet.{u} := toSSet.obj (Y.A.obj.obj ⟨X⟩)

/-- The projection `Y(P_q) → Y(S¹_q)`. -/
abbrev pP (K : SimplexCategoryᵒᵖ) : ev Y (pathObj.obj K) ⟶ ev Y (circle.obj K) :=
  labAct Y (pathProj.app K)

/-- `Y(P(θ))`. -/
abbrev pT {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : ev Y (pathObj.obj K) ⟶ ev Y (pathObj.obj L) :=
  labAct Y (pathObj.map θ)

/-- `Y(S¹(θ))`. -/
abbrev cT {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : ev Y (circle.obj K) ⟶ ev Y (circle.obj L) :=
  labAct Y (circle.map θ)

/-- The path square commutes. -/
lemma sqW {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : pP Y K ≫ cT Y θ = pT Y θ ≫ pP Y L := by
  rw [← labAct_comp Y _ _ (suppMono_pathProj K), ← labAct_comp Y _ _ (suppMono_pathObj θ)]
  exact congrArg (labAct Y) (pathProj.naturality θ).symm

/-- **The path square of `Y` at `θ` is homotopy cartesian.** -/
def PSq {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : Prop :=
  IsHomotopyCartesian sSetFact (cT Y θ) (pP Y L) (pP Y K) (pT Y θ) (sqW Y θ)

/-- **`PSq` is invariant under objectwise weak maps of `D`-algebras.** -/
theorem psq_iff_of_diagWeak {Y Y' : Dmonad.{u}.Algebra} (f : Y ⟶ Y') (hf : DiagWeak f.f)
    {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : PSq Y θ ↔ PSq Y' θ :=
  PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (toSSet.map (f.f.hom.app ⟨circle.obj K⟩)) (toSSet.map (f.f.hom.app ⟨pathObj.obj L⟩))
    (toSSet.map (f.f.hom.app ⟨circle.obj L⟩)) (toSSet.map (f.f.hom.app ⟨pathObj.obj K⟩))
    (labAct_hom f _) (labAct_hom f _) (labAct_hom f _) (labAct_hom f _)
    (hf _) (hf _) (hf _) (hf _)

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
