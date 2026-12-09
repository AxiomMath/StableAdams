module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import StableAdams.Topology.PL.FiniteAffineChart
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.PL.ProjectedFiberSeparation

@[expose] public section

/-!
# The graph excision deformation

Core geometric step of two-cell relative excision, in the generic chart setting of
`RelativeCategoryHammocks.AffineSep`.

Let `g' : I^{m+1} → Z` (Hausdorff `Z`, the last coordinate distinguished, written in the
*last-bottom-face* convention) have finite affine chart data in finitely many charts `χα α` of
dimension `r + 1` and one chart `χ` of dimension `s + 1`, with `m + 1 ≤ r + s`. Assume the last
bottom face misses every `χα α`, and the last top face and the coordinate sides miss `χ`. Then
there are points `p α ∈ χα α`, `q ∈ χ` and a deformation `F v = g' ∘ mix v` (`v ∈ I`), read in
the *last-top-face* convention through the reflection of the last coordinate, such that

* `F 0 = g' ∘ refl` (the original cube in the top-face convention);
* the jar (`t = 0`) is always sent where `g'` sends the last top face, the coordinate sides are
  never moved (`F v = g' ∘ refl` there);
* the last top face of every `F v` misses all `p α`;
* `F 1` misses `q`.

This is `f_v(x, t) = f(x, v φ(x) + (1 - v φ(x)) t)` for the separator `φ` of
`exists_separating_graph`, conjugated by `t ↦ 1 - t`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.AffineSep

variable {m : ℕ}

/-- Reflection of the last coordinate. -/
def reflLast (y : Fin (m + 1) → I) : Fin (m + 1) → I := Fin.snoc (Fin.init y) (σ (y (Fin.last m)))

lemma continuous_reflLast : Continuous (reflLast (m := m)) :=
  Continuous.finSnoc (continuous_pi fun _ => continuous_apply _)
    (unitInterval.continuous_symm.comp (continuous_apply _))

lemma reflLast_last (y : Fin (m + 1) → I) : reflLast y (Fin.last m) = σ (y (Fin.last m)) := by
  simp [reflLast]

lemma init_reflLast (y : Fin (m + 1) → I) : Fin.init (reflLast y) = Fin.init y := by
  simp [reflLast]

lemma reflLast_reflLast (y : Fin (m + 1) → I) : reflLast (reflLast y) = y := by
  rw [reflLast, init_reflLast, reflLast_last, unitInterval.symm_symm, Fin.snoc_init_self]

/-- The mixed last coordinate `v φ + (1 - v φ)(1 - t)`. -/
def mixVal (φ : ℝ) (hφ : 0 ≤ φ ∧ φ < 1) (v t : I) : I :=
  ⟨v * φ + (1 - v * φ) * (1 - t), by
    obtain ⟨hv0, hv1⟩ := v.2
    obtain ⟨ht0, ht1⟩ := t.2
    have h1 : 0 ≤ (v : ℝ) * φ := mul_nonneg hv0 hφ.1
    have h2 : (v : ℝ) * φ ≤ 1 := by nlinarith
    have h3 : 0 ≤ (1 - (v : ℝ) * φ) * (1 - t) := mul_nonneg (by linarith) (by linarith)
    have h4 : (1 - (v : ℝ) * φ) * (1 - t) ≤ 1 - (v : ℝ) * φ := by nlinarith
    constructor
    · linarith
    · linarith⟩

/-- The deformation of the cube coordinates. -/
def mix (φ : C(Fin m → I, ℝ)) (hφ : ∀ y, 0 ≤ φ y ∧ φ y < 1) (v : I) (y : Fin (m + 1) → I) :
    Fin (m + 1) → I :=
  Fin.snoc (Fin.init y) (mixVal (φ (Fin.init y)) (hφ _) v (y (Fin.last m)))

lemma continuous_mix (φ : C(Fin m → I, ℝ)) (hφ : ∀ y, 0 ≤ φ y ∧ φ y < 1) :
    Continuous fun p : I × (Fin (m + 1) → I) => mix φ hφ p.1 p.2 := by
  refine Continuous.finSnoc ((continuous_pi fun _ => continuous_apply _).comp continuous_snd) ?_
  refine Continuous.subtype_mk ?_ _
  have hφc : Continuous fun p : I × (Fin (m + 1) → I) => φ (Fin.init p.2) :=
    φ.continuous.comp ((continuous_pi fun _ => continuous_apply _).comp continuous_snd)
  have hv : Continuous fun p : I × (Fin (m + 1) → I) => ((p.1 : I) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous fun p : I × (Fin (m + 1) → I) => ((p.2 (Fin.last m) : I) : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)
  exact (hv.mul hφc).add ((continuous_const.sub (hv.mul hφc)).mul (continuous_const.sub ht))

lemma init_mix (φ : C(Fin m → I, ℝ)) (hφ : ∀ y, 0 ≤ φ y ∧ φ y < 1) (v : I)
    (y : Fin (m + 1) → I) : Fin.init (mix φ hφ v y) = Fin.init y := by
  simp [mix]

lemma mix_last (φ : C(Fin m → I, ℝ)) (hφ : ∀ y, 0 ≤ φ y ∧ φ y < 1) (v : I)
    (y : Fin (m + 1) → I) :
    ((mix φ hφ v y (Fin.last m) : I) : ℝ) =
      v * φ (Fin.init y) + (1 - v * φ (Fin.init y)) * (1 - y (Fin.last m)) := by
  simp [mix, mixVal]

lemma mix_zero (φ : C(Fin m → I, ℝ)) (hφ : ∀ y, 0 ≤ φ y ∧ φ y < 1) (y : Fin (m + 1) → I) :
    mix φ hφ 0 y = reflLast y := by
  rw [← Fin.snoc_init_self (mix φ hφ 0 y), ← Fin.snoc_init_self (reflLast y), init_mix,
    init_reflLast]
  congr 1
  apply Subtype.ext
  rw [mix_last, reflLast_last]
  simp

lemma mix_of_last_zero (φ : C(Fin m → I, ℝ)) (hφ : ∀ y, 0 ≤ φ y ∧ φ y < 1) (v : I)
    {y : Fin (m + 1) → I} (hy : y (Fin.last m) = 0) :
    mix φ hφ v y = Fin.snoc (Fin.init y) 1 := by
  rw [← Fin.snoc_init_self (mix φ hφ v y), init_mix]
  congr 1
  apply Subtype.ext
  rw [mix_last, hy]
  simp

lemma mix_of_boundary (φ : C(Fin m → I, ℝ)) (hφ : ∀ y, 0 ≤ φ y ∧ φ y < 1)
    (hφ0 : ∀ y ∈ Cube.boundary (Fin m), φ y = 0) (v : I) {y : Fin (m + 1) → I}
    (hy : Fin.init y ∈ Cube.boundary (Fin m)) : mix φ hφ v y = reflLast y := by
  rw [← Fin.snoc_init_self (mix φ hφ v y), ← Fin.snoc_init_self (reflLast y), init_mix,
    init_reflLast]
  congr 1
  apply Subtype.ext
  rw [mix_last, reflLast_last, hφ0 _ hy]
  simp

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] {r s : ℕ}

/-- **The graph excision deformation.** -/
theorem graph_deformation {N : ℕ} {g' : C(Fin (m + 1) → I, Z)}
    {χα : Fin N → CellChart Z (r + 1)} (Dα : ∀ α, FiniteAffineChartData g' (χα α))
    {χ : CellChart Z (s + 1)} (D : FiniteAffineChartData g' χ) (hdim : m + 1 ≤ r + s)
    (hbot : ∀ x : Fin (m + 1) → I, x (Fin.last m) = 0 → ∀ α, g' x ∉ (χα α).e)
    (htop : ∀ x : Fin (m + 1) → I, x (Fin.last m) = 1 → g' x ∉ χ.e)
    (hside : ∀ x : Fin (m + 1) → I, Fin.init x ∈ Cube.boundary (Fin m) → g' x ∉ χ.e) :
    ∃ (p : Fin N → Z) (q : Z) (M : C(I × (Fin (m + 1) → I), Fin (m + 1) → I)),
      (∀ α, p α ∈ (χα α).e) ∧ q ∈ χ.e ∧
      (∀ y, M (0, y) = reflLast y) ∧
      (∀ (v : I) (y : Fin (m + 1) → I), y (Fin.last m) = 0 →
        M (v, y) = Fin.snoc (Fin.init y) 1) ∧
      (∀ (v : I) (y : Fin (m + 1) → I), Fin.init y ∈ Cube.boundary (Fin m) →
        M (v, y) = reflLast y) ∧
      (∀ (v : I) (y : Fin (m + 1) → I), y (Fin.last m) = 1 → ∀ α, g' (M (v, y)) ≠ p α) ∧
      (∀ y : Fin (m + 1) → I, g' (M (1, y)) ≠ q) := by
  obtain ⟨p, q, -, -, hdisj⟩ := exists_separated_points Dα D hdim
  obtain ⟨φ, hφ01, hφ0, hq, hp⟩ := exists_separating_graph p q hdisj
    (fun x hx h => htop x hx (h ▸ q.2)) (fun x hx h => hside x hx (h ▸ q.2))
    (fun α x hx h => hbot x hx α (h ▸ (p α).2))
  refine ⟨fun α => (p α : Z), q, ⟨fun pr => mix φ hφ01 pr.1 pr.2, continuous_mix φ hφ01⟩,
    fun α => (p α).2, q.2, fun y => mix_zero φ hφ01 y,
    fun v y hy => mix_of_last_zero φ hφ01 v hy, fun v y hy => mix_of_boundary φ hφ01 hφ0 v hy,
    ?_, ?_⟩
  · intro v y hy α h
    have h1 := hp α _ h
    change φ (Fin.init (mix φ hφ01 v y)) < ((mix φ hφ01 v y (Fin.last m) : I) : ℝ) at h1
    rw [mix_last, init_mix, hy] at h1
    obtain ⟨hv0, hv1⟩ := v.2
    have := hφ01 (Fin.init y)
    simp only [Icc.coe_one, sub_self, mul_zero, add_zero] at h1
    nlinarith [mul_le_mul_of_nonneg_right hv1 this.1]
  · intro y h
    have h1 := hq _ h
    change ((mix φ hφ01 1 y (Fin.last m) : I) : ℝ) < φ (Fin.init (mix φ hφ01 1 y)) at h1
    rw [mix_last, init_mix] at h1
    obtain ⟨ht0, ht1⟩ := (y (Fin.last m)).2
    have := hφ01 (Fin.init y)
    simp only [Icc.coe_one, one_mul] at h1
    nlinarith [mul_nonneg (sub_nonneg.2 this.2.le) (sub_nonneg.2 ht1)]

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision
