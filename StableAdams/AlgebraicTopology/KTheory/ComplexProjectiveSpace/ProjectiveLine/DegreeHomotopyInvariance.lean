module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Degree
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.KTheory.LineBundle.NowhereZeroSection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of the clutching degree; the degree of a line class on `ℂP¹`

* `Sec.ofEq`: sections transported along a pointwise equality of classifying maps;
* `prism H c`: a homotopy of lines restricted to a chart, on the contractible compact metric `Dk × I`; sections over
  both prisms (`exists_prism_sec`);
* **`hasDeg_homotopy`**: homotopic lines have the same degree (the transition loops of prism sections form a free
  homotopy of loops, `isWind_homotopy`);
* **`degL`**: the degree of a line class `L ∈ VectS (ℂP¹)`, with **`hasDeg_of_mk`** for every representative;
  **`degL_hopf`**: `deg H = -1`.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open ProjectionFamilyClassifyingMap Hopf Wind

instance : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- Sections transported along a pointwise equality. -/
def Sec.ofEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {G : C(X, MS)} {N : ℕ} (S : Sec G N)
    (φ : C(Y, X)) (g : C(Y, MS)) (hg : ∀ y, g y = G (φ y)) : Sec g N where
  good y n hn := by rw [hg] at hn ⊢; exact S.good (φ y) n hn
  s y := S.s (φ y)
  cont := S.cont.comp φ.continuous
  fix y := by
    have e : matF g N y = matF G N (φ y) := by unfold matF; rw [hg]
    rw [e]; exact S.fix _
  ne y := S.ne _

theorem matF_grass' {X : Type} [TopologicalSpace X] {g : C(X, MS)} {N : ℕ} (h : Good g N)
    (hg1 : ∀ z, (g z).1 = 1) (z : X) : matF g N z ∈ Grass 1 N := by
  obtain ⟨Q, hQ⟩ := h z 1 (hg1 z)
  rw [matF_eq hQ]; exact Q.2

variable {f f' : C(Grass 1 2, MS)}

theorem homotopy_rank (hf1 : ∀ x, (f x).1 = 1) (H : f.Homotopy f') (s : I) (x : Grass 1 2) :
    (H (s, x)).1 = 1 := by
  have hc : Continuous fun s : I => (H (s, x)).1 :=
    continuous_rankMS (H.toContinuousMap.comp ⟨fun s => (s, x), by fun_prop⟩)
  rw [PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) hc (x := s) (y := 0), H.apply_zero, hf1]

/-- The homotopy on a chart prism. -/
def prism (H : f.Homotopy f') (c : C(Dk, Grass 1 2)) : C(Dk × I, MS) :=
  ⟨fun p => H (p.2, c p.1), H.continuous.comp (continuous_snd.prodMk (c.continuous.comp continuous_fst))⟩

theorem exists_prism_sec (hf1 : ∀ x, (f x).1 = 1) (H : f.Homotopy f') :
    ∃ N, Nonempty (Sec (prism H c0) N) ∧ Nonempty (Sec (prism H c1) N) := by
  have hsec : ∀ c : C(Dk, Grass 1 2), ∃ M, Nonempty (Sec (prism H c) M) := fun c => by
    have hr : ∀ p, (prism H c p).1 = 1 := fun p => homotopy_rank hf1 H p.2 (c p.1)
    have hL : (⟦prism H c⟧ : VectS (Dk × I)) = 1 := line_eq_one_of_contractible hr
    obtain ⟨M, hM, s, hs, hfx⟩ := exists_section (X := Dk × I) hr hL
    exact ⟨M, ⟨⟨hM, s, hs, fun x => (hfx x).1, fun x => (hfx x).2⟩⟩⟩
  obtain ⟨M₀, ⟨S₀⟩⟩ := hsec c0
  obtain ⟨M₁, ⟨S₁⟩⟩ := hsec c1
  exact ⟨max M₀ M₁, ⟨S₀.raise (le_max_left _ _)⟩, ⟨S₁.raise (le_max_right _ _)⟩⟩

/-- The slice `z ↦ (z, s)`. -/
def slc (s : I) : C(Dk, Dk × I) := ⟨fun z => (z, s), by fun_prop⟩

/-- **Homotopic lines have the same degree.** -/
theorem hasDeg_homotopy (hf1 : ∀ x, (f x).1 = 1) (hf1' : ∀ x, (f' x).1 = 1) (H : f.Homotopy f') {n : ℤ}
    (h : HasDeg f hf1 n) : HasDeg f' hf1' n := by
  obtain ⟨N, ⟨S0⟩, ⟨S1⟩⟩ := exists_prism_sec hf1 H
  -- the sections at both ends
  let a0 : Sec (f.comp c0) N := S0.ofEq (slc 0) _ fun z => (H.apply_zero (c0 z)).symm
  let a1 : Sec (f.comp c1) N := S1.ofEq (slc 0) _ fun z => (H.apply_zero (c1 z)).symm
  let b0 : Sec (f'.comp c0) N := S0.ofEq (slc 1) _ fun z => (H.apply_one (c0 z)).symm
  let b1 : Sec (f'.comp c1) N := S1.ofEq (slc 1) _ fun z => (H.apply_one (c1 z)).symm
  have hr0 : ∀ p, (prism H c0 p).1 = 1 := fun p => homotopy_rank hf1 H p.2 (c0 p.1)
  -- the loop homotopy
  have hne : ∀ p : I × I, star (S0.s (wP p.2, p.1)) ⬝ᵥ S1.s (wN p.2, p.1) ≠ 0 := fun p => by
    have hP := matF_grass' S0.good hr0 (wP p.2, p.1)
    have e : matF (prism H c1) N (wN p.2, p.1) = matF (prism H c0) N (wP p.2, p.1) := by
      change matF H.toContinuousMap N (p.1, c1 (wN p.2)) = matF H.toContinuousMap N (p.1, c0 (wP p.2))
      rw [chart_circle]
    refine inner_ne_of_fix ⟨_, hP⟩ (S0.fix _) ?_ (S0.ne _) (S1.ne _)
    change matF (prism H c0) N (wP p.2, p.1) *ᵥ _ = _
    rw [← e]; exact S1.fix _
  let Hl : C(I × I, Cx) := ⟨fun p => ⟨_, hne p⟩, by
    refine Continuous.subtype_mk ?_ _
    show Continuous fun p : I × I => ∑ i, star (S0.s (wP p.2, p.1) i) * S1.s (wN p.2, p.1) i
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (S0.cont.comp ((continuous_wP.comp continuous_snd).prodMk continuous_fst))).star.mul
        ((continuous_apply i).comp (S1.cont.comp ((continuous_wN.comp continuous_snd).prodMk continuous_fst)))⟩
  have hloop : ∀ s, Hl (s, 0) = Hl (s, 1) := fun s => Subtype.ext (by
    change star (S0.s (wP 0, s)) ⬝ᵥ S1.s (wN 0, s) = star (S0.s (wP 1, s)) ⬝ᵥ S1.s (wN 1, s)
    rw [wP_zero_one, wN_zero_one])
  have e0 : Hl.comp ⟨fun t => (0, t), by fun_prop⟩ = trL hf1 a0 a1 := ContinuousMap.ext fun _ => rfl
  have e1 : Hl.comp ⟨fun t => (1, t), by fun_prop⟩ = trL hf1' b0 b1 := ContinuousMap.ext fun _ => rfl
  obtain ⟨m, hm⟩ := wind_exists (trL hf1 a0 a1) (trL_loop hf1 a0 a1)
  have hnm : m = n := hasDeg_unique hf1 ⟨N, a0, a1, hm⟩ h
  rw [hnm] at hm
  refine ⟨N, b0, b1, ?_⟩
  rw [← e1]
  exact isWind_homotopy Hl hloop (by rw [e0]; exact hm)

/-! ### The degree of a line class -/

/-- **The degree of a line class on `ℂP¹`.** -/
def degL (L : VectS (Grass 1 2)) (hL : IsLine L) : ℤ :=
  Classical.choose (hasDeg_exists (f := Quotient.out L) (fun x => by
    have := hL x; rwa [← Quotient.out_eq L] at this))

theorem hasDeg_of_mk (f : C(Grass 1 2, MS)) (hf1 : ∀ x, (f x).1 = 1) :
    HasDeg f hf1 (degL ⟦f⟧ hf1) := by
  have hout : ∀ x, ((Quotient.out (⟦f⟧ : VectS (Grass 1 2))) x).1 = 1 := fun x => by
    have := hf1 x
    have hq := Quotient.out_eq (⟦f⟧ : VectS (Grass 1 2))
    have : rankS (⟦Quotient.out (⟦f⟧ : VectS (Grass 1 2))⟧ : VectS (Grass 1 2)) x = 1 := by
      rw [hq]; exact hf1 x
    exact this
  have hspec := Classical.choose_spec (hasDeg_exists (f := Quotient.out (⟦f⟧ : VectS (Grass 1 2))) hout)
  obtain ⟨H⟩ := Quotient.exact (Quotient.out_eq (⟦f⟧ : VectS (Grass 1 2)))
  exact hasDeg_homotopy hout hf1 H hspec

/-- **The degree of the Hopf line is `-1`.** -/
theorem degL_hopf : degL ⟦hopfLine⟧ isLine_hopf = -1 :=
  hasDeg_unique hopf1 (hasDeg_of_mk hopfLine hopf1) hasDeg_hopf

theorem line1 : ∀ x : Grass 1 2, ((lineS : C(Grass 1 2, MS)) x).1 = 1 := fun _ => rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
