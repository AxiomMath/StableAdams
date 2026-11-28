module

public import StableAdams.Analysis.Complex.Germ.AtPoint
public import StableAdams.Analysis.Complex.Germ.AtOrigin
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Translation of analytic germs

On the models
`StableAdams.EtaleHomotopyType.AnalyticLocal.anGermAt y` and `anGerm n`: the translation
`transEquiv y : anGermAt y ≃ₐ[ℂ] anGerm n`, sending the germ of `f` to the germ of `w ↦ f (y + w)`,
with inverse `z ↦ f (z - y)`, and `transEquiv y (polyAt y p) = polyGerm y p`.
-/

noncomputable section

open Filter Topology

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open StableAdams.EtaleHomotopyType.AnalyticLocal

variable {n : ℕ}

lemma tendsto_add_left (y : Fin n → ℂ) :
    Tendsto (fun w : Fin n → ℂ => y + w) (𝓝 0) (𝓝 y) := by
  have h : Tendsto (fun w : Fin n → ℂ => y + w) (𝓝 0) (𝓝 (y + 0)) :=
    tendsto_const_nhds.add tendsto_id
  rwa [add_zero] at h

lemma tendsto_sub_right (y : Fin n → ℂ) :
    Tendsto (fun z : Fin n → ℂ => z - y) (𝓝 y) (𝓝 0) := by
  have h : Tendsto (fun z : Fin n → ℂ => z - y) (𝓝 y) (𝓝 (y - y)) :=
    tendsto_id.sub tendsto_const_nhds
  rwa [sub_self] at h

/-- Germs at `y` to germs at `0`: `f ↦ f (y + ·)`. -/
def transGerm (y : Fin n → ℂ) (g : Germ (𝓝 y) ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  g.compTendsto (fun w => y + w) (tendsto_add_left y)

/-- Germs at `0` to germs at `y`: `f ↦ f (· - y)`. -/
def untransGerm (y : Fin n → ℂ) (g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) : Germ (𝓝 y) ℂ :=
  g.compTendsto (fun z => z - y) (tendsto_sub_right y)

lemma transGerm_coe (y : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) :
    transGerm y (f : Germ (𝓝 y) ℂ) = ((fun w => f (y + w)) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

lemma untransGerm_coe (y : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) :
    untransGerm y (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = ((fun z => f (z - y)) : Germ (𝓝 y) ℂ) := rfl

lemma analyticAt_comp_add {y : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f y) :
    AnalyticAt ℂ (fun w => f (y + w)) 0 := by
  have h : AnalyticAt ℂ (fun w : Fin n → ℂ => y + w) 0 := analyticAt_const.add analyticAt_id
  exact AnalyticAt.comp (g := f) (by simpa using hf) h

lemma analyticAt_comp_sub {y : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun z => f (z - y)) y := by
  have h : AnalyticAt ℂ (fun z : Fin n → ℂ => z - y) y := analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp (g := f) (by simpa using hf) h

lemma transGerm_mem {y : Fin n → ℂ} (g : anGermAt y) : transGerm y g.1 ∈ anGerm n := by
  obtain ⟨f, hf, hfg⟩ := g.2
  rw [← hfg]
  exact ⟨_, analyticAt_comp_add hf, rfl⟩

lemma untransGerm_mem (y : Fin n → ℂ) (g : anGerm n) : untransGerm y g.1 ∈ anGermAt y := by
  obtain ⟨f, hf, hfg⟩ := g.2
  rw [← hfg]
  exact ⟨_, analyticAt_comp_sub hf, rfl⟩

/-- **The translation equivalence** `anGermAt y ≃ₐ[ℂ] anGerm n`. -/
def transEquiv (y : Fin n → ℂ) : anGermAt y ≃ₐ[ℂ] anGerm n where
  toFun g := ⟨transGerm y g.1, transGerm_mem g⟩
  invFun g := ⟨untransGerm y g.1, untransGerm_mem y g⟩
  left_inv g := by
    apply Subtype.ext
    obtain ⟨f, -, hfg⟩ := g.2
    change untransGerm y (transGerm y g.1) = g.1
    rw [← hfg, transGerm_coe, untransGerm_coe]
    congr 1
    funext z
    simp
  right_inv g := by
    apply Subtype.ext
    obtain ⟨f, -, hfg⟩ := g.2
    change transGerm y (untransGerm y g.1) = g.1
    rw [← hfg, untransGerm_coe, transGerm_coe]
    congr 1
    funext w
    simp
  map_mul' g h := by
    apply Subtype.ext
    obtain ⟨f, -, hfg⟩ := g.2
    obtain ⟨k, -, hkh⟩ := h.2
    change transGerm y (g.1 * h.1) = transGerm y g.1 * transGerm y h.1
    rw [← hfg, ← hkh]
    rfl
  map_add' g h := by
    apply Subtype.ext
    obtain ⟨f, -, hfg⟩ := g.2
    obtain ⟨k, -, hkh⟩ := h.2
    change transGerm y (g.1 + h.1) = transGerm y g.1 + transGerm y h.1
    rw [← hfg, ← hkh]
    rfl
  commutes' c := rfl

/-- On an analytic representative: `f ↦ (w ↦ f (y + w))`. -/
lemma transEquiv_mk (y : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f y) :
    transEquiv y (anGermAt.mk f hf) = anGerm.mk (fun w => f (y + w)) (analyticAt_comp_add hf) :=
  rfl

/-- The inverse on a representative: `f ↦ (z ↦ f (z - y))`. -/
lemma transEquiv_symm_mk (y : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    (transEquiv y).symm (anGerm.mk f hf) = anGermAt.mk (fun z => f (z - y)) (analyticAt_comp_sub hf) :=
  rfl

theorem transEquiv_polyAt_apply (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    transEquiv y (polyAt y p) = polyGerm y p := rfl

theorem transEquiv_symm_polyGerm (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    (transEquiv y).symm (polyGerm y p) = polyAt y p := by
  rw [← transEquiv_polyAt_apply, AlgEquiv.symm_apply_apply]

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra
