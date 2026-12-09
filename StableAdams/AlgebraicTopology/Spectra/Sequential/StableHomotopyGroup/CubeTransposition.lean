module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeSuspension
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transposing two cube coordinates inverts an absolute class

For boundary-based absolute cubes `p : Ω^ N X x` (Mathlib `GenLoop`, group law = reversed
concatenation, inverse = reflection
`GenLoop.symmAt`), precomposition with the transposition of two distinct coordinates `i ≠ j`
represents the inverse: `⟦transposeLoop i j p⟧ = ⟦p⟧⁻¹` (`transposeLoop_inv`).

Proof: in centred coordinates `v = y - 1/2` of the two affected axes, with
`r = diag(-1,1)`, `A_s = (1-s)·1 + s·J`, `J(v₁,v₂) = (-v₂,v₁)`, `τ = r J` the swap, the maps
`v ↦ clamp(λ M v)` (other coordinates fixed) send the cube boundary into the boundary whenever
`‖λ M v‖_∞ ≥ 1/2` on `‖v‖_∞ = 1/2`. Instead of a sup-norm normalisation the maps clamp
(`Set.projIcc`), which avoids division: the chain
`r = clamp(1·r) ~ clamp(2·r) = clamp(2·rA₀) ~ clamp(2·rA₁) = clamp(2·τ) ~ clamp(1·τ) = τ`
consists of boundary-preserving homotopies (the middle one because
`‖rA_s v‖₂² = ((1-s)² + s²)‖v‖₂² ≥ ‖v‖₂²/2`). Composing `p` with a boundary-preserving homotopy
gives a homotopy rel the whole boundary (`precompLoop_homotopic`), and reflection is the inverse
(`HomotopyGroup.inv_spec`).

Second clause: for an absolute cube `p` of `X` at `a ∈ A`, `F = S_abs p`,
`F(x, y, z) = [z, p(x, y)]`, and `G = S_rel (j p)`, `G(x, z, y) = [z, p(x, y)]`, satisfy
`G = F ∘ τ` in the last two coordinates (`sRel_jStarGen_eq`), so
`j S_abs = (S_rel j)⁻¹` on classes in every degree where both sides are groups
(`jStar_sAbs_eq_inv`), and in the abelian range (relative degree `n + 3`) this reads
`jS_abs = -S_rel j` additively (`jStarHom_comp_sAbsHom_additive`).

Scope: only coordinates of ABSOLUTE cubes are exchanged, before `j`; nothing is
claimed about exchanging the distinguished relative coordinate on arbitrary relative cubes.
-/

open scoped unitInterval Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

section Precomp

variable {N : Type*} {X : Type*} [TopologicalSpace X] {x : X}

/-- Precomposition of a boundary-based cube with a self-map of the cube preserving the boundary. -/
def precompLoop (p : Ω^ N X x) (φ : C(I^ N, I^ N)) (hφ : ∀ y ∈ Cube.boundary N, φ y ∈ Cube.boundary N) :
    Ω^ N X x :=
  ⟨p.1.comp φ, fun y hy => p.2 _ (hφ y hy)⟩

theorem precompLoop_apply (p : Ω^ N X x) (φ : C(I^ N, I^ N)) (hφ) (y : I^ N) :
    precompLoop p φ hφ y = p (φ y) := rfl

/-- A boundary-preserving homotopy of cube self-maps induces a homotopy rel the whole boundary. -/
theorem precompLoop_homotopic (p : Ω^ N X x) (H : C(I × I^ N, I^ N))
    (hH : ∀ s, ∀ y ∈ Cube.boundary N, H (s, y) ∈ Cube.boundary N) :
    GenLoop.Homotopic
      (precompLoop p (H.comp ⟨fun y => (0, y), by fun_prop⟩) (fun y hy => hH 0 y hy))
      (precompLoop p (H.comp ⟨fun y => (1, y), by fun_prop⟩) (fun y hy => hH 1 y hy)) :=
  ⟨{ toFun := fun sy => p (H sy)
     continuous_toFun := p.1.continuous.comp H.continuous
     map_zero_left := fun y => rfl
     map_one_left := fun y => rfl
     prop' := fun s y hy => by
       change p (H (s, y)) = p (H (0, y))
       exact (p.2 _ (hH s y hy)).trans (p.2 _ (hH 0 y hy)).symm }⟩

end Precomp

section Mix

variable {N : Type*} [DecidableEq N]

/-- The clamp `ℝ → I`. -/
abbrev clampI (r : ℝ) : I := Set.projIcc (0 : ℝ) 1 zero_le_one r

/-- `y ↦ clamp(1/2 + l M (y - 1/2))` on the coordinates `i, j`, `M = [[a, b], [c, d]]`, other
coordinates fixed. -/
def mixPt (i j : N) (l a b c d : ℝ) (y : I^ N) : I^ N := fun k =>
  if k = i then clampI (1 / 2 + l * (a * ((y i : ℝ) - 1 / 2) + b * ((y j : ℝ) - 1 / 2)))
  else if k = j then clampI (1 / 2 + l * (c * ((y i : ℝ) - 1 / 2) + d * ((y j : ℝ) - 1 / 2)))
  else y k

/-- The sup-norm condition making `mixPt` boundary-preserving. -/
def MixCond (l a b c d : ℝ) : Prop :=
  ∀ u w : ℝ, |u| ≤ 1 / 2 → |w| ≤ 1 / 2 → (|u| = 1 / 2 ∨ |w| = 1 / 2) →
    1 / 2 ≤ |l * (a * u + b * w)| ∨ 1 / 2 ≤ |l * (c * u + d * w)|

theorem clampI_mem_ends {z : ℝ} (hz : 1 / 2 ≤ |z|) : clampI (1 / 2 + z) = 0 ∨ clampI (1 / 2 + z) = 1 := by
  rcases le_abs'.1 hz with h | h
  · left
    exact Set.projIcc_of_le_left _ (by linarith)
  · right
    exact Set.projIcc_of_right_le _ (by linarith)

theorem clampI_coe_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ((clampI r : I) : ℝ) = r := by
  show ((Set.projIcc (0 : ℝ) 1 zero_le_one r : I) : ℝ) = r
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

theorem abs_sub_half_le (t : I) : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]

theorem abs_sub_half_of_end {t : I} (h : t = 0 ∨ t = 1) : |(t : ℝ) - 1 / 2| = 1 / 2 := by
  rcases h with rfl | rfl <;> norm_num

theorem mixPt_mem_boundary {i j : N} (hij : i ≠ j) {l a b c d : ℝ} (h : MixCond l a b c d)
    {y : I^ N} (hy : y ∈ Cube.boundary N) : mixPt i j l a b c d y ∈ Cube.boundary N := by
  obtain ⟨k, hk⟩ := hy
  by_cases hki : k = i
  · subst hki
    rcases h _ _ (abs_sub_half_le _) (abs_sub_half_le _) (Or.inl (abs_sub_half_of_end hk)) with
      h1 | h1
    · exact ⟨k, by simp only [mixPt, ↓reduceIte]; exact clampI_mem_ends h1⟩
    · exact ⟨j, by simp only [mixPt, hij.symm, ↓reduceIte]; exact clampI_mem_ends h1⟩
  by_cases hkj : k = j
  · subst hkj
    rcases h _ _ (abs_sub_half_le _) (abs_sub_half_le _) (Or.inr (abs_sub_half_of_end hk)) with
      h1 | h1
    · exact ⟨i, by simp only [mixPt, ↓reduceIte]; exact clampI_mem_ends h1⟩
    · exact ⟨k, by simp only [mixPt, hki, ↓reduceIte]; exact clampI_mem_ends h1⟩
  · exact ⟨k, by simp only [mixPt, hki, hkj, ↓reduceIte]; exact hk⟩

theorem continuous_mixPt {Z : Type*} [TopologicalSpace Z] (i j : N) {L A B C D : Z → ℝ}
    (hL : Continuous L) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) {Y : Z → I^ N} (hY : Continuous Y) :
    Continuous fun z => mixPt i j (L z) (A z) (B z) (C z) (D z) (Y z) := by
  have hi : Continuous fun z => ((Y z i : I) : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp hY)
  have hj : Continuous fun z => ((Y z j : I) : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply j).comp hY)
  refine continuous_pi fun k => ?_
  simp only [mixPt]
  split_ifs
  · exact continuous_projIcc.comp (continuous_const.add (hL.mul ((hA.mul (hi.sub continuous_const)).add
      (hB.mul (hj.sub continuous_const)))))
  · exact continuous_projIcc.comp (continuous_const.add (hL.mul ((hC.mul (hi.sub continuous_const)).add
      (hD.mul (hj.sub continuous_const)))))
  · exact (continuous_apply k).comp hY

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The cube `p ∘ mixPt`. -/
def mixLoop (p : Ω^ N X x) {i j : N} (hij : i ≠ j) (l a b c d : ℝ) (h : MixCond l a b c d) :
    Ω^ N X x :=
  precompLoop p ⟨mixPt i j l a b c d, continuous_mixPt i j continuous_const continuous_const
      continuous_const continuous_const continuous_const continuous_id⟩
    (fun _ hy => mixPt_mem_boundary hij h hy)

theorem mixLoop_apply (p : Ω^ N X x) {i j : N} (hij : i ≠ j) (l a b c d : ℝ) (h) (y : I^ N) :
    mixLoop p hij l a b c d h y = p (mixPt i j l a b c d y) := rfl

theorem mixLoop_congr (p : Ω^ N X x) {i j : N} (hij : i ≠ j) {l a b c d l' a' b' c' d' : ℝ}
    (h : MixCond l a b c d) (h' : MixCond l' a' b' c' d') (e1 : l = l') (e2 : a = a') (e3 : b = b')
    (e4 : c = c') (e5 : d = d') : mixLoop p hij l a b c d h = mixLoop p hij l' a' b' c' d' h' := by
  subst e1 e2 e3 e4 e5; rfl

/-- A continuous family of admissible parameters gives a homotopy rel boundary. -/
theorem mixLoop_homotopic (p : Ω^ N X x) {i j : N} (hij : i ≠ j) {L A B C D : I → ℝ}
    (hL : Continuous L) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (h : ∀ s, MixCond (L s) (A s) (B s) (C s) (D s)) :
    GenLoop.Homotopic (mixLoop p hij (L 0) (A 0) (B 0) (C 0) (D 0) (h 0))
      (mixLoop p hij (L 1) (A 1) (B 1) (C 1) (D 1) (h 1)) :=
  precompLoop_homotopic p ⟨fun sy => mixPt i j (L sy.1) (A sy.1) (B sy.1) (C sy.1) (D sy.1) sy.2,
      continuous_mixPt i j (hL.comp continuous_fst) (hA.comp continuous_fst)
        (hB.comp continuous_fst) (hC.comp continuous_fst) (hD.comp continuous_fst) continuous_snd⟩
    (fun s _ hy => mixPt_mem_boundary hij (h s) hy)

/-! ### The three admissible families -/

/-- `λ · r`, `λ ≥ 1`. -/
theorem mixCond_refl {l : ℝ} (hl : 1 ≤ l) : MixCond l (-1) 0 0 1 := by
  intro u w _ _ h
  rcases h with h | h
  · left; rw [abs_mul, show -1 * u + 0 * w = -u by ring, abs_neg, h, abs_of_pos (by linarith)]
    nlinarith
  · right; rw [abs_mul, show 0 * u + 1 * w = w by ring, h, abs_of_pos (by linarith)]
    nlinarith

/-- `λ · τ`, `λ ≥ 1`. -/
theorem mixCond_swap {l : ℝ} (hl : 1 ≤ l) : MixCond l 0 1 1 0 := by
  intro u w _ _ h
  rcases h with h | h
  · right; rw [abs_mul, show 1 * u + 0 * w = u by ring, h, abs_of_pos (by linarith)]
    nlinarith
  · left; rw [abs_mul, show 0 * u + 1 * w = w by ring, h, abs_of_pos (by linarith)]
    nlinarith

/-- `2 · r A_s`, `r A_s = [[-(1-s), s], [s, 1-s]]`, `0 ≤ s ≤ 1`. -/
theorem mixCond_rot {s : ℝ} : MixCond 2 (-(1 - s)) s s (1 - s) := by
  intro u w hu hw h
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  have q1 : (2 * (-(1 - s) * u + s * w)) ^ 2 < (1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  have q2 : (2 * (s * u + (1 - s) * w)) ^ 2 < (1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
  have hs : 1 / 2 ≤ (1 - s) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (2 * s - 1)]
  have huw : 1 / 4 ≤ u ^ 2 + w ^ 2 := by
    rcases h with h | h
    · have : u ^ 2 = 1 / 4 := by rw [← sq_abs, h]; norm_num
      nlinarith [sq_nonneg w]
    · have : w ^ 2 = 1 / 4 := by rw [← sq_abs, h]; norm_num
      nlinarith [sq_nonneg u]
  have key : (2 * (-(1 - s) * u + s * w)) ^ 2 + (2 * (s * u + (1 - s) * w)) ^ 2 =
      4 * (((1 - s) ^ 2 + s ^ 2) * (u ^ 2 + w ^ 2)) := by ring
  nlinarith [mul_le_mul hs huw (by norm_num) (by positivity)]

end Mix

/-! ### Transposition of two absolute coordinates is inversion -/

section Transposition

variable {N : Type*} [DecidableEq N] {X : Type*} [TopologicalSpace X] {x : X}

/-- Precomposition of an absolute cube with the transposition of the coordinates `i, j`:
`(transposeLoop i j p) y = p (y ∘ swap i j)`. -/
def transposeLoop (i j : N) (p : Ω^ N X x) : Ω^ N X x :=
  ⟨p.1.comp ⟨fun y => y ∘ Equiv.swap i j, by fun_prop⟩, fun y hy => p.2 _ (by
    obtain ⟨k, hk⟩ := hy
    exact ⟨Equiv.swap i j k, by
      show y (Equiv.swap i j (Equiv.swap i j k)) = 0 ∨ y (Equiv.swap i j (Equiv.swap i j k)) = 1
      rw [Equiv.swap_apply_self]; exact hk⟩)⟩

theorem transposeLoop_apply (i j : N) (p : Ω^ N X x) (y : I^ N) :
    transposeLoop i j p y = p (y ∘ Equiv.swap i j) := rfl

theorem symmAt_eq_mixLoop (p : Ω^ N X x) {i j : N} (hij : i ≠ j) :
    GenLoop.symmAt i p = mixLoop p hij 1 (-1) 0 0 1 (mixCond_refl le_rfl) := by
  refine GenLoop.ext _ _ fun y => ?_
  change p (fun k => if k = i then σ (y i) else y k) = p (mixPt i j 1 (-1) 0 0 1 y)
  congr 1
  funext k
  simp only [mixPt]
  split_ifs with h1 h2
  · apply Subtype.ext
    rw [unitInterval.coe_symm_eq, clampI_coe_of_mem (by linarith [(y i).2.2])
      (by linarith [(y i).2.1])]
    ring
  · subst h2
    apply Subtype.ext
    rw [clampI_coe_of_mem (by linarith [(y k).2.1]) (by linarith [(y k).2.2])]
    ring
  · rfl

theorem transposeLoop_eq_mixLoop (p : Ω^ N X x) {i j : N} (hij : i ≠ j) :
    transposeLoop i j p = mixLoop p hij 1 0 1 1 0 (mixCond_swap le_rfl) := by
  refine GenLoop.ext _ _ fun y => ?_
  change p (y ∘ Equiv.swap i j) = p (mixPt i j 1 0 1 1 0 y)
  congr 1
  funext k
  simp only [mixPt, Function.comp_apply]
  split_ifs with h1 h2
  · subst h1
    rw [Equiv.swap_apply_left]
    apply Subtype.ext
    rw [clampI_coe_of_mem (by linarith [(y j).2.1]) (by linarith [(y j).2.2])]
    ring
  · subst h2
    rw [Equiv.swap_apply_right]
    apply Subtype.ext
    rw [clampI_coe_of_mem (by linarith [(y i).2.1]) (by linarith [(y i).2.2])]
    ring
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [DecidableEq N] in
theorem homotopic_of_eq {f g f' g' : Ω^ N X x} (h : GenLoop.Homotopic f g) (hf : f = f')
    (hg : g = g') : GenLoop.Homotopic f' g' := hf ▸ hg ▸ h

/-- The reflection in coordinate `i` and the transposition of `i, j` are homotopic rel the full
boundary. -/
theorem symmAt_homotopic_transposeLoop (p : Ω^ N X x) {i j : N} (hij : i ≠ j) :
    GenLoop.Homotopic (GenLoop.symmAt i p) (transposeLoop i j p) := by
  rw [symmAt_eq_mixLoop p hij, transposeLoop_eq_mixLoop p hij]
  -- stage 1: `λ r`, `λ : 1 → 2`
  have s1 := mixLoop_homotopic p hij (L := fun s => 1 + (s : ℝ)) (A := fun _ => -1) (B := fun _ => 0)
    (C := fun _ => 0) (D := fun _ => 1) (by fun_prop) continuous_const continuous_const
    continuous_const continuous_const (fun s => mixCond_refl (by linarith [s.2.1]))
  -- stage 2: `2 r A_s`, `s : 0 → 1`
  have s2 := mixLoop_homotopic p hij (L := fun _ => 2) (A := fun s => -(1 - (s : ℝ)))
    (B := fun s => (s : ℝ)) (C := fun s => (s : ℝ)) (D := fun s => 1 - (s : ℝ)) continuous_const
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun s => mixCond_rot)
  -- stage 3: `λ τ`, `λ : 1 → 2`, used backwards
  have s3 := mixLoop_homotopic p hij (L := fun s => 1 + (s : ℝ)) (A := fun _ => 0) (B := fun _ => 1)
    (C := fun _ => 1) (D := fun _ => 0) (by fun_prop) continuous_const continuous_const
    continuous_const continuous_const (fun s => mixCond_swap (by linarith [s.2.1]))
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at s1 s2 s3
  have h1 : GenLoop.Homotopic (mixLoop p hij 1 (-1) 0 0 1 (mixCond_refl le_rfl))
      (mixLoop p hij 2 (-1) 0 0 1 (mixCond_refl one_le_two)) :=
    homotopic_of_eq s1 (mixLoop_congr p hij _ _ (by norm_num) rfl rfl rfl rfl)
      (mixLoop_congr p hij _ _ (by norm_num) rfl rfl rfl rfl)
  have h2 : GenLoop.Homotopic (mixLoop p hij 2 (-1) 0 0 1 (mixCond_refl one_le_two))
      (mixLoop p hij 2 0 1 1 0 (mixCond_swap one_le_two)) :=
    homotopic_of_eq s2
      (mixLoop_congr p hij _ _ rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (mixLoop_congr p hij _ _ rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h3 : GenLoop.Homotopic (mixLoop p hij 1 0 1 1 0 (mixCond_swap le_rfl))
      (mixLoop p hij 2 0 1 1 0 (mixCond_swap one_le_two)) :=
    homotopic_of_eq s3 (mixLoop_congr p hij _ _ (by norm_num) rfl rfl rfl rfl)
      (mixLoop_congr p hij _ _ (by norm_num) rfl rfl rfl rfl)
  exact h1.trans (h2.trans h3.symm)

/-- **`absolute-cube-transposition-inverse`, first clause.** Precomposing a boundary-based
absolute cube by the transposition of two distinct coordinate axes represents its inverse in its
homotopy group (Mathlib's group law: reversed concatenation, inverse `symmAt`). -/
theorem transposeLoop_inv [Nonempty N] {i j : N} (hij : i ≠ j) (p : Ω^ N X x) :
    (⟦transposeLoop i j p⟧ : HomotopyGroup N X x) = ((⟦p⟧)⁻¹ : HomotopyGroup N X x) := by
  rw [HomotopyGroup.inv_spec (i := i)]
  exact Quotient.sound (symmAt_homotopic_transposeLoop p hij).symm

end Transposition

/-! ### `j S_abs = - S_rel j` -/

section Sign

variable {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

/-- `S_rel (j p) = j (S_abs p ∘ τ)`, `τ` exchanging the last two coordinates: both are
`(x, z, y) ↦ [z, p (x, y)]` resp. `(x, y, z) ↦ [z, p (x, y)]`. -/
theorem sRel_jStarGen_eq {n : ℕ} (p : Ω^ (Fin (n + 1)) X (a : X)) :
    sRel (RelHomotopyGroup.jStarGen (A := A) (a := a) p) =
      RelHomotopyGroup.jStarGen (A := suspSub A (a : X)) (a := suspPt a)
        (transposeLoop (Fin.last n).castSucc (Fin.last (n + 1)) (sAbs p)) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  rw [← snoc_snoc_init y]
  generalize Fin.init (Fin.init y) = x
  generalize Fin.init y (Fin.last n) = u
  generalize y (Fin.last (n + 1)) = t
  rw [sRel_apply_snoc]
  change _ = sAbs p ((Fin.snoc (Fin.snoc x u) t : I^ Fin (n + 2)) ∘
    Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
  have : ((Fin.snoc (Fin.snoc x u) t : I^ Fin (n + 2)) ∘
      Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) = Fin.snoc (Fin.snoc x t) u := by
    funext k
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne
            (Fin.castSucc_lt_last k).ne) (Fin.castSucc_lt_last _).ne]
        simp only [Fin.snoc_castSucc]
  rw [this, sAbs_apply_snoc]
  rfl

/-- **`j S_abs = (S_rel j)⁻¹`** on classes, in every degree where the relative set is a group
(relative degree `n + 2`, absolute input of degree `n + 1`). -/
theorem jStar_sAbs_eq_inv (n : ℕ) (c : HomotopyGroup (Fin (n + 1)) X (a : X)) :
    StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup.jStar (n + 2) (Susp (a : X)) (suspSub A (a : X))
        (suspPt a) (sAbsMap (n + 1) c) =
      (sRelMap n (StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup.jStar (n + 1) X A a c))⁻¹ := by
  induction c using Quotient.inductionOn with | h p => ?_
  have ht := transposeLoop_inv (N := Fin (n + 2)) (Fin.castSucc_lt_last (Fin.last n)).ne (sAbs p)
  have key := (congrArg
    (RelHomotopyGroup.jStarHom n (Susp (a : X)) (suspSub A (a : X)) (suspPt a)) ht).trans
    (map_inv (RelHomotopyGroup.jStarHom n (Susp (a : X)) (suspSub A (a : X)) (suspPt a)) _)
  exact ((inv_inv _).symm.trans (congrArg Inv.inv key.symm)).trans
    (congrArg Inv.inv (congrArg (Quotient.mk _) (sRel_jStarGen_eq p)).symm)

/-- The same identity written additively, `j S_abs = - S_rel j`. -/
theorem jStarHom_comp_sAbsHom_additive (n : ℕ) (c : HomotopyGroup (Fin (n + 2)) X (a : X)) :
    (Additive.ofMul (RelHomotopyGroup.jStarHom (n + 1) (Susp (a : X)) (suspSub A (a : X))
        (suspPt a) (sAbsHom (n + 1) c)) : Additive (π_rel (n + 3) _ _ (suspPt a))) =
      -Additive.ofMul (sRelHom (a := a) n (RelHomotopyGroup.jStarHom n X A a c)) := by
  rw [← ofMul_inv]
  exact congrArg Additive.ofMul (jStar_sAbs_eq_inv (n + 1) c)

end Sign

end StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison
