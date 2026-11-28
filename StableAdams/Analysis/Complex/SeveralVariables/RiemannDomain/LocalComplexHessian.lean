module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.Cutoff
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint

@[expose] public section

/-!
# Local versions of the `ℂⁿ` identities

The commutator `[∂̄_k, δ_j] = -φ_{jk̄}` (`dbarJ_deltaJ`) and the Hermitian symmetry of the complex
Hessian (`conj_hessC`) were proved for globally smooth data. They hold at a point `z` whenever the
data are smooth near `z`. The data are replaced by globally smooth ones agreeing near `z`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

lemma eqOn_dzJ {W : Set (Fin n → ℂ)} (hW : IsOpen W) {F F' : (Fin n → ℂ) → ℂ}
    (h : EqOn F F' W) (j : Fin n) : EqOn (dzJ j F) (dzJ j F') W := fun w hw =>
  dzJ_congr j (Filter.eventuallyEq_of_mem (hW.mem_nhds hw) h)

lemma eqOn_dbarJ {W : Set (Fin n → ℂ)} (hW : IsOpen W) {F F' : (Fin n → ℂ) → ℂ}
    (h : EqOn F F' W) (j : Fin n) : EqOn (SCV.dbarJ j F) (SCV.dbarJ j F') W := fun w hw =>
  dbarJ_congr j (Filter.eventuallyEq_of_mem (hW.mem_nhds hw) h)

lemma eqOn_phC {W : Set (Fin n → ℂ)} {φ φ' : (Fin n → ℂ) → ℝ} (h : EqOn φ φ' W) :
    EqOn (phC φ) (phC φ') W := fun w hw => by simp [phC, h hw]

lemma eqOn_deltaJ {W : Set (Fin n → ℂ)} (hW : IsOpen W) {φ φ' : (Fin n → ℂ) → ℝ}
    (hφ : EqOn φ φ' W) {F F' : (Fin n → ℂ) → ℂ} (h : EqOn F F' W) (j : Fin n) :
    EqOn (deltaJ φ j F) (deltaJ φ' j F') W := fun w hw => by
  simp only [deltaJ, eqOn_dzJ hW h j hw, eqOn_dzJ hW (eqOn_phC hφ) j hw, h hw]

/-- **Global replacement** of data smooth on an open set. -/
lemma exists_global_replacement {V : Set (Fin n → ℂ)} (hV : IsOpen V) {z : Fin n → ℂ}
    (hz : z ∈ V) {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ V) {G : (Fin n → ℂ) → ℂ}
    (hG : ContDiffOn ℝ ∞ G V) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ ∃ φ' : (Fin n → ℂ) → ℝ, ∃ G' : (Fin n → ℂ) → ℂ,
      ContDiff ℝ ∞ φ' ∧ ContDiff ℝ ∞ G' ∧ EqOn φ φ' W ∧ EqOn G G' W := by
  have hK : IsCompact ({z} : Set (Fin n → ℂ)) := isCompact_singleton
  have hKV : ({z} : Set (Fin n → ℂ)) ⊆ V := singleton_subset_iff.2 hz
  obtain ⟨φ', hφ', V₁, hV₁, hzV₁, hφeq⟩ := exists_global_weight hV hK hKV hφ
  obtain ⟨χ, hχ, -, hχV, hχ1, -⟩ := exists_cutoff hV hK hKV
  obtain ⟨V₂, hV₂, hzV₂, hχ1'⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hzV₁ rfl, hzV₂ rfl⟩, φ', fun w => G w * (χ w : ℂ), hφ',
    contDiff_mul_of_tsupport hV hG (Complex.ofRealCLM.contDiff.comp hχ)
      ((tsupport_comp_subset (map_zero Complex.ofRealCLM) χ).trans hχV),
    fun w hw => (hφeq w hw.1).symm, fun w hw => ?_⟩
  simp [show χ w = 1 from hχ1' hw.2]

/-- **The commutator `[∂̄_k, δ_j] = -φ_{jk̄}`** for data smooth near `z`. -/
lemma dbarJ_deltaJ_at {V : Set (Fin n → ℂ)} (hV : IsOpen V) {z : Fin n → ℂ} (hz : z ∈ V)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ V) {G : (Fin n → ℂ) → ℂ}
    (hG : ContDiffOn ℝ ∞ G V) (j k : Fin n) :
    SCV.dbarJ k (deltaJ φ j G) z = deltaJ φ j (SCV.dbarJ k G) z - hessC φ j k z * G z := by
  obtain ⟨W, hW, hzW, φ', G', hφ', hG', hφW, hGW⟩ := exists_global_replacement hV hz hφ hG
  have h1 : SCV.dbarJ k (deltaJ φ j G) z = SCV.dbarJ k (deltaJ φ' j G') z :=
    eqOn_dbarJ hW (eqOn_deltaJ hW hφW hGW j) k hzW
  have h2 : deltaJ φ j (SCV.dbarJ k G) z = deltaJ φ' j (SCV.dbarJ k G') z :=
    eqOn_deltaJ hW hφW (eqOn_dbarJ hW hGW k) j hzW
  have h3 : hessC φ j k z = hessC φ' j k z :=
    (hessC_eq hW (fun w hw => (hφW hw).symm) j k hzW).symm
  rw [h1, h2, h3, hGW hzW, dbarJ_deltaJ hφ' hG' j k z]

/-- **Hermitian symmetry of the complex Hessian** for `φ` smooth near `z`. -/
lemma conj_hessC_at {V : Set (Fin n → ℂ)} (hV : IsOpen V) {z : Fin n → ℂ} (hz : z ∈ V)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ V) (j k : Fin n) :
    conj (hessC φ j k z) = hessC φ k j z := by
  obtain ⟨W, hW, hzW, φ', -, hφ', -, hφW, -⟩ :=
    exists_global_replacement hV hz hφ (G := fun _ => 0) contDiffOn_const
  rw [← hessC_eq hW (fun w hw => (hφW hw).symm) j k hzW,
    ← hessC_eq hW (fun w hw => (hφW hw).symm) k j hzW, conj_hessC hφ' j k z]

end RDom

end StableAdams.EtaleHomotopyType
