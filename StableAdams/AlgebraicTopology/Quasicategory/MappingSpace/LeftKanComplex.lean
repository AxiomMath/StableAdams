module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
public import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Left mapping objects of quasicategories are Kan

For a quasicategory `X`, a left horn `Λ_k[n+1] → M^L_X(x, z)` (`k ≤ n`) is the inner horn
`Λ_{k+1}[n+2] → X` whose `0`-face is the constant simplex at `z` and whose other faces are the given
simplices (face `j` of `M^L` is face `j + 1` of `X`); an inner filler is a filler in `M^L`, its vertex
`0` and `0`-face being prescribed. Hence `M^L_X(x, z)` lifts all left horns, so it is Kan.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace Core

open SSet

variable {X : SSet.{u}} (x z : X _⦋0⦌)

lemma ext0_δ {n : ℕ} (j : Fin (n + 2)) : ext0 (SimplexCategory.δ j) = SimplexCategory.δ j.succ := by
  ext t : 3
  induction t using Fin.cases with
  | zero => rfl
  | succ t =>
    change (Fin.succAbove j t).succ = Fin.succAbove j.succ t.succ
    rw [Fin.succ_succAbove_succ]

lemma LMap_δ_val {n : ℕ} (j : Fin (n + 2)) (σ : (LMap x z) _⦋n + 1⦌) :
    ((LMap x z).δ j σ).1 = X.δ j.succ σ.1 := by
  change X.map (ext0 (SimplexCategory.δ j)).op σ.1 = _
  rw [ext0_δ]
  rfl

lemma yoneda_const {n : ℕ} : SSet.yonedaEquiv (SSet.const z : (Δ[n] : SSet.{u}) ⟶ X) =
    X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op z := rfl

lemma face_of_map {n : ℕ} (j : Fin (n + 2)) (g : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ j (SSet.yonedaEquiv g) = SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ g) :=
  SSet.yonedaEquiv_naturality (SimplexCategory.δ j) g

/-- **Left horns in `M^L_X(x, z)` fill.** -/
theorem LMap_leftHorn [X.Quasicategory] {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1))
    (t : (Λ[n + 1, k] : SSet.{u}) ⟶ LMap x z) :
    ∃ l : (Δ[n + 1] : SSet.{u}) ⟶ LMap x z, Λ[n + 1, k].ι ≫ l = t := by
  let s : ∀ j : Fin (n + 2), j ≠ k → (LMap x z) _⦋n⦌ := fun j hj => SSet.yonedaEquiv (horn.ι k j hj ≫ t)
  have hsk : ∀ j : Fin (n + 2), j.succ ≠ k.succ → j ≠ k := fun j h e => h (by rw [e])
  let F : ∀ j' : Fin (n + 3), j' ≠ k.succ → ((Δ[n + 1] : SSet.{u}) ⟶ X) := fun j' =>
    Fin.cases (fun _ => SSet.const z) (fun j hj => SSet.yonedaEquiv.symm (s j (hsk j hj)).1) j'
  have F0 : ∀ h, F 0 h = SSet.const z := fun _ => rfl
  have Fs : ∀ (j : Fin (n + 2)) h, F j.succ h = SSet.yonedaEquiv.symm (s j (hsk j h)).1 := fun _ _ => rfl
  -- the `0`-face condition on the given faces
  have s0 : ∀ j hj, SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm (s j hj).1 = SSet.const z := by
    intro j hj
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yoneda_const]
    exact (s j hj).2.2
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro a b ha hb hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b =>
        rw [F0, Fs, SSet.comp_const]
        exact (s0 b _).symm
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b =>
        rw [Fs, Fs]
        obtain _ | n := n
        · exfalso
          have h1 := Fin.val_ne_of_ne (hsk a ha)
          have h2 := Fin.val_ne_of_ne (hsk b hb)
          have h3 : a.val < b.val := Fin.succ_lt_succ_iff.1 hab
          have h4 := hk
          rw [Fin.lt_def] at h4
          simp only [Fin.val_last] at h4
          have := a.isLt
          have := b.isLt
          omega
        · have hab' : a < b := Fin.succ_lt_succ_iff.1 hab
          have hc := (horn.IsCompatible.of_hom t) a b (hsk a ha) (hsk b hb) hab'
          have hc' := congrArg SSet.yonedaEquiv hc
          beta_reduce at hc'
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc'
          change (LMap x z).δ _ (s a _) = (LMap x z).δ _ (s b _) at hc'
          have hv := congrArg Subtype.val hc'
          rw [LMap_δ_val, LMap_δ_val] at hv
          apply SSet.yonedaEquiv.injective
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          convert hv using 3 <;> ext <;> simp
  let Φ := hF.desc
  have h0 : 0 < k.succ := Fin.succ_pos k
  have hn : k.succ < Fin.last (n + 2) := by
    rw [Fin.lt_def] at hk ⊢; simp only [Fin.val_succ, Fin.val_last] at hk ⊢; omega
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' Φ h0 hn
  have hface : ∀ (j' : Fin (n + 3)) (hj' : j' ≠ k.succ), SSet.stdSimplex.δ j' ≫ σ = F j' hj' := by
    intro j' hj'
    rw [← horn.ι_ι k.succ j' hj', Category.assoc, ← hσ, horn.IsCompatible.ι_desc]
  let ρ : X _⦋n + 2⦌ := SSet.yonedaEquiv σ
  have hρ0 : X.map (SimplexCategory.δ (0 : Fin (n + 3))).op ρ =
      X.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op z := by
    change X.δ 0 ρ = _
    rw [face_of_map, hface 0 (Fin.succ_ne_zero k).symm, F0, yoneda_const]
  have hlast : Fin.last (n + 1) ≠ k := (ne_of_lt hk).symm
  have hρx : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op ρ = x := by
    have hc : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0 =
        SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 ≫ SimplexCategory.δ (Fin.last (n + 1)).succ := by
      ext t : 3; rfl
    rw [hc, op_comp, Functor.map_comp_apply]
    change X.map _ (X.δ (Fin.last (n + 1)).succ ρ) = x
    rw [face_of_map, hface _ (fun e => hlast (Fin.succ_injective _ e)), Fs, Equiv.apply_symm_apply]
    exact (s _ _).2.1
  let ρ' : (LMap x z) _⦋n + 1⦌ := ⟨ρ, hρx, hρ0⟩
  refine ⟨SSet.yonedaEquiv.symm ρ', ?_⟩
  apply horn.hom_ext'
  intro j hj
  rw [← Category.assoc, horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [LMap_δ_val]
  change X.δ j.succ ρ = _
  rw [face_of_map, hface _ (fun e => hj (Fin.succ_injective _ e)), Fs, Equiv.apply_symm_apply]

/-- **`M^L_X(x, z)` lifts all left horns.** -/
theorem LMap_leftKan [X.Quasicategory] : leftFibrations (terminal.from (LMap x z)) := by
  intro A B j hj
  obtain ⟨k, hk⟩ := hj
  constructor
  intro t b sq
  obtain ⟨l, hl⟩ := LMap_leftHorn x z k hk t
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- **Left mapping objects of quasicategories are Kan.** -/
theorem LMap_kanComplex [X.Quasicategory] : KanComplex (LMap x z) :=
  kanComplex_of_leftKan (LMap_leftKan x z)

end Core

end StableAdams.SectionedFibrationClassification
