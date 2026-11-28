module

public import Mathlib.Topology.FiberBundle.Trivialization
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.Topology.Grassmannian.InfiniteLocalSection
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.VectorBundle.Tautological.InfiniteLocalTriviality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local triviality of the infinite principal bundle `q∞ : F∞(n) → G∞(n)`

Over every chart `gsChart V₀`:

* `prCoord S V = Sᴴ V` (finitely supported `tsum`, `n × n`), on stages `Wᴴ V` (`prCoord_pad`);
* `unit_of_q_eq`: if two frames have the same projection, `Wᴴ V ∈ U(n)`;
* **`trivPr V₀ : Bundle.Trivialization (UG (Fin n)) (qInfC n)`**, `V ↦ (q∞ V, sec(q∞ V)ᴴ V)` with inverse
  `(P, u) ↦ sec(P) · u`, base set the chart (`trivPr_baseSet`);
* **`isSerreFibration_qInf`**: `q∞ : F∞(n) → G∞(n)` is a Serre fibration
  (`isSerreFibration_of_locallyTrivial`), with contractible total space (`contractibleSpace_Finf`).
-/

noncomputable section

open Matrix Topology Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N₀ : ℕ}

/-- The fibre coordinate `Sᴴ V` on padded frames. -/
def prCoord (S V : ℕ → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun a b => ∑' i, star (S i a) * V i b

theorem prCoord_pad {M : ℕ} (W V : Frame n M) : prCoord (padF n M W) (padF n M V) = W.1ᴴ * V.1 := by
  ext a b
  rw [prCoord, tsum_eq_sum (s := Finset.range M) (fun i hi => by
    simp only [Finset.mem_range, not_lt] at hi
    simp [padF, not_lt.2 hi])]
  rw [← Fin.sum_univ_eq_sum_range (fun i => star (padF n M W i a) * padF n M V i b) M]
  simp [Matrix.mul_apply, conjTranspose_apply, padF]

/-- **Frames with the same projection differ by a unitary.** -/
theorem unit_of_q_eq {M : ℕ} (W V : Frame n M) (h : q W = q V) : W.1ᴴ * V.1 ∈ UG (Fin n) := by
  have hq : W.1 * W.1ᴴ = V.1 * V.1ᴴ := congrArg Subtype.val h
  rw [Unitary.mem_iff]
  constructor
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc W.1, hq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, V.2, Matrix.one_mul, V.2]
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V.1, ← hq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, W.2, Matrix.one_mul, W.2]

/-- The projection `q∞` as a bundled continuous map. -/
def qInfC (n : ℕ) : C(Finf n, Ginf n) := ⟨qInf, continuous_qInf⟩

variable (V₀ : Frame n N₀)

theorem prCoord_mem (V : Finf n) (h : qInf V ∈ gsChart V₀) : prCoord (gsSec V₀ ⟨qInf V, h⟩).1 V.1 ∈ UG (Fin n) := by
  obtain ⟨M, V', rfl⟩ := Union.exists_stg _ V
  have h' : stgG n M (q V') ∈ gsChart V₀ := by rw [← qInf_stg]; exact h
  have e : gsSec V₀ ⟨qInf (stgF n M V'), h⟩ = gsSec V₀ ⟨stgG n M (q V'), h'⟩ := by
    congr 1; exact Subtype.ext (qInf_stg V')
  rw [e, gsSec_stg V₀ _ h']
  change prCoord (padF n M _) (padF n M V') ∈ _
  rw [prCoord_pad]
  exact unit_of_q_eq _ _ (q_gsSecStage V₀ _ _)

open Classical in
/-- The forward map, totally defined. -/
def prFwd (V : Finf n) : UG (Fin n) := if h : qInf V ∈ gsChart V₀ then ⟨_, prCoord_mem V₀ V h⟩ else 1

open Classical in
/-- The inverse map, totally defined. -/
def prInv (p : Ginf n × UG (Fin n)) : Finf n :=
  if h : p.1 ∈ gsChart V₀ then actInf (gsSec V₀ ⟨p.1, h⟩) p.2 else actInf (stgF n N₀ V₀) p.2

theorem prFwd_of_mem (V : Finf n) (h : qInf V ∈ gsChart V₀) :
    (prFwd V₀ V : Matrix (Fin n) (Fin n) ℂ) = prCoord (gsSec V₀ ⟨qInf V, h⟩).1 V.1 := by
  classical
  simp only [prFwd, h, ↓reduceDIte]

theorem prInv_of_mem (p : Ginf n × UG (Fin n)) (h : p.1 ∈ gsChart V₀) :
    prInv V₀ p = actInf (gsSec V₀ ⟨p.1, h⟩) p.2 := by
  classical
  simp only [prInv, h, ↓reduceDIte]

theorem prFwd_stg {M : ℕ} (V : Frame n M) (h : stgG n M (q V) ∈ gsChart V₀) :
    (prFwd V₀ (stgF n M V) : Matrix (Fin n) (Fin n) ℂ) =
      (gsSecStage V₀ (q V) ((stgG_mem_gsChart V₀ _).1 h)).1ᴴ * V.1 := by
  have h0 : qInf (stgF n M V) ∈ gsChart V₀ := by rw [qInf_stg]; exact h
  rw [prFwd_of_mem V₀ _ h0]
  have e : gsSec V₀ ⟨qInf (stgF n M V), h0⟩ = gsSec V₀ ⟨stgG n M (q V), h⟩ := by
    congr 1; exact Subtype.ext (qInf_stg V)
  rw [e, gsSec_stg V₀ _ h]
  exact prCoord_pad _ _

theorem qInf_prInv (p : Ginf n × UG (Fin n)) (h : p.1 ∈ gsChart V₀) : qInf (prInv V₀ p) = p.1 := by
  rw [prInv_of_mem V₀ p h, qInf_actInf, qInf_gsSec]

theorem prInv_left_stg {M : ℕ} (V' : Frame n M) (h' : stgG n M (q V') ∈ gsChart V₀) :
    actInf (gsSec V₀ ⟨stgG n M (q V'), h'⟩) (prFwd V₀ (stgF n M V')) = stgF n M V' := by
  rw [gsSec_stg V₀ _ h']
  set S := gsSecStage V₀ (q V') ((stgG_mem_gsChart V₀ _).1 h')
  have hu : prFwd V₀ (stgF n M V') = ⟨S.1ᴴ * V'.1, unit_of_q_eq _ _ (q_gsSecStage V₀ _ _)⟩ :=
    Subtype.ext (prFwd_stg V₀ V' h')
  rw [hu, actInf_stg]
  apply congrArg (stgF n M)
  apply Subtype.ext
  have hq : S.1 * S.1ᴴ = V'.1 * V'.1ᴴ := congrArg Subtype.val (q_gsSecStage V₀ (q V') _)
  show S.1 * (S.1ᴴ * V'.1) = V'.1
  rw [← Matrix.mul_assoc, hq, Matrix.mul_assoc, V'.2, Matrix.mul_one]

theorem prInv_left (V : Finf n) (h : qInf V ∈ gsChart V₀) : prInv V₀ (qInf V, prFwd V₀ V) = V := by
  obtain ⟨M, V', rfl⟩ := Union.exists_stg _ V
  have h' : stgG n M (q V') ∈ gsChart V₀ := by rw [← qInf_stg]; exact h
  rw [prInv_of_mem V₀ (qInf (stgF n M V'), prFwd V₀ (stgF n M V')) h]
  show actInf (gsSec V₀ ⟨qInf (stgF n M V'), h⟩) (prFwd V₀ (stgF n M V')) = _
  have e : gsSec V₀ ⟨qInf (stgF n M V'), h⟩ = gsSec V₀ ⟨stgG n M (q V'), h'⟩ :=
    congrArg (gsSec V₀) (Subtype.ext (qInf_stg V'))
  rw [e]
  exact prInv_left_stg V₀ V' h'

theorem prInv_right (p : Ginf n × UG (Fin n)) (h : p.1 ∈ gsChart V₀) :
    (qInf (prInv V₀ p), prFwd V₀ (prInv V₀ p)) = p := by
  refine Prod.ext (qInf_prInv V₀ p h) ?_
  obtain ⟨P, u⟩ := p
  obtain ⟨M, P', rfl⟩ := Union.exists_stg _ P
  have hu := (stgG_mem_gsChart V₀ P').1 h
  set S := gsSecStage V₀ P' hu
  have e1 : prInv V₀ (stgG n M P', u) = stgF n M (act S u) := by
    rw [prInv_of_mem V₀ _ h]; show actInf (gsSec V₀ ⟨stgG n M P', h⟩) u = _
    rw [gsSec_stg V₀ _ h, actInf_stg]
  have hq : q (act S u) = P' := by rw [q_act, q_gsSecStage]
  have hm : stgG n M (q (act S u)) ∈ gsChart V₀ := by rw [hq]; exact h
  apply Subtype.ext
  show (prFwd V₀ (prInv V₀ (stgG n M P', u)) : Matrix (Fin n) (Fin n) ℂ) = u
  rw [e1, prFwd_stg V₀ _ hm, gsSecStage_congr V₀ hq _ hu]
  change S.1ᴴ * (S.1 * (u : Matrix (Fin n) (Fin n) ℂ)) = u
  rw [← Matrix.mul_assoc, S.2, Matrix.one_mul]

theorem prTo_cont : ContinuousOn (fun V : Finf n => (qInf V, prFwd V₀ V)) (qInf ⁻¹' gsChart V₀) := by
  refine continuous_qInf.continuousOn.prodMk ?_
  refine Union.continuousOn_of_stg _ ((isOpen_gsChart V₀).preimage continuous_qInf) fun M => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hS := (continuous_gsSecStage V₀ M).comp (Continuous.subtype_mk
    ((continuous_q).comp continuous_subtype_val)
    (fun V : ↥(stgF n M ⁻¹' (qInf ⁻¹' gsChart V₀)) =>
      (stgG_mem_gsChart V₀ (q V.1)).1 (by rw [← qInf_stg]; exact V.2)))
  have hmat : Continuous fun V : ↥(stgF n M ⁻¹' (qInf ⁻¹' gsChart V₀)) =>
      (gsSecStage V₀ (q V.1) ((stgG_mem_gsChart V₀ (q V.1)).1 (by rw [← qInf_stg]; exact V.2))).1ᴴ * V.1.1 :=
    (continuous_subtype_val.comp hS).matrix_conjTranspose.matrix_mul
      (continuous_subtype_val.comp continuous_subtype_val)
  refine (hmat.subtype_mk (fun V => unit_of_q_eq _ _ (q_gsSecStage V₀ _ _))).congr ?_
  intro V
  exact Subtype.ext (prFwd_stg V₀ V.1 (by rw [← qInf_stg]; exact V.2)).symm

theorem prInv_cont : ContinuousOn (prInv V₀) (gsChart V₀ ×ˢ (univ : Set (UG (Fin n)))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_actInf.comp (((continuous_gsSec V₀).comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun q : ↥(gsChart V₀ ×ˢ (univ : Set (UG (Fin n)))) => q.2.1))).prodMk
      (continuous_snd.comp continuous_subtype_val))).congr ?_
  intro q
  exact (prInv_of_mem V₀ q.1 q.2.1).symm

/-- **The local trivialization of the infinite principal bundle.** -/
def trivPr : Bundle.Trivialization (UG (Fin n)) (qInfC n) where
  toFun V := (qInf V, prFwd V₀ V)
  invFun := prInv V₀
  source := qInf ⁻¹' gsChart V₀
  target := gsChart V₀ ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' p hp := by
    show qInf (prInv V₀ p) ∈ gsChart V₀
    rw [qInf_prInv V₀ p hp.1]; exact hp.1
  left_inv' V h := prInv_left V₀ V h
  right_inv' p hp := prInv_right V₀ p hp.1
  open_source := (isOpen_gsChart V₀).preimage continuous_qInf
  open_target := (isOpen_gsChart V₀).prod isOpen_univ
  continuousOn_toFun := prTo_cont V₀
  continuousOn_invFun := prInv_cont V₀
  baseSet := gsChart V₀
  open_baseSet := isOpen_gsChart V₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem trivPr_baseSet : (trivPr V₀).baseSet = gsChart V₀ := rfl

/-- **`q∞ : F∞(n) → G∞(n)` is a Serre fibration** (with contractible total space `contractibleSpace_Finf`). -/
theorem isSerreFibration_qInf : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (qInfC n) :=
  StableAdams.ArithmeticFractureSquare.Serre.isSerreFibration_of_locallyTrivial (F := UG (Fin n)) fun P => by
    obtain ⟨N₀, V₀, hP⟩ := exists_gsChart P
    exact ⟨trivPr V₀, hP⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
