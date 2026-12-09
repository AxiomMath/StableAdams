module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.TruncatedHomotopy
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.KanComplex
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerves of groupoids are Kan complexes

* `kanComplex_cosk_trunc_of_lowHornFill`: `cosk n (tr n Z)` is Kan as soon as `Z` fills all horns
  of dimension `≤ n + 1`. This generalizes `kanComplex_cosk_trunc`: high horns are filled through
  the truncation for any `Z`.
* `kanComplex_of_iso`: Kan complexes are closed under isomorphism.
* `lowHornFill_nerve`: the nerve of a groupoid fills horns of dimensions `1, 2, 3`.
  - Inner horns are filled by Mathlib's `Quasicategory (nerve C)`.
  - Outer horns `Λ[2,0]`, `Λ[2,2]`, `Λ[3,0]`, `Λ[3,3]` are filled explicitly, using inverses and
    cancellation.
* **`kanComplex_nerve`**: the nerve of a groupoid is a Kan complex. Nerves are `2`-coskeletal
  (Mathlib `isoCoskOfIsCoskeletal`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace CoskTest

/-- Horn filling in dimensions `≤ n + 1`. -/
def LowHornFill (Z : SSet.{u}) (n : ℕ) : Prop :=
  ∀ (m : ℕ), m ≤ n → ∀ (i : Fin (m + 2)) (f : ∀ j, j ≠ i → ((Δ[m] : SSet.{u}) ⟶ Z)),
    horn.IsCompatible f → ∃ φ : Δ[m + 1] ⟶ Z, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj

/-- **`cosk n (tr n Z)` is Kan when `Z` fills horns of dimension `≤ n + 1`.** -/
theorem kanComplex_cosk_trunc_of_lowHornFill (Z : SSet.{u}) (n : ℕ) (h : LowHornFill Z n) :
    KanComplex ((coskT n).obj ((SimplicialObject.truncation n).obj Z)) := by
  rw [KanComplex.iff]
  intro m i f hf
  by_cases hm : m ≤ n
  · choose g hg using fun j (hj : j ≠ i) => unitC_comp_surjective hm (f j hj)
    have hg' : horn.IsCompatible g := by
      obtain _ | m := m
      · trivial
      · intro j k hj hk hjk
        refine unitC_comp_injective (n := n) (k := m) (by omega) ?_
        rw [Category.assoc, Category.assoc, hg, hg]
        exact hf j k hj hk hjk
    obtain ⟨φ, hφ⟩ := h m hm i g hg'
    refine ⟨φ ≫ unitC Z n, fun j hj => ?_⟩
    rw [← Category.assoc, hφ, hg]
  · have := isIso_trunc_horn_ι (n := n) i (by lia)
    let t := hf.desc
    let φ := (adj n).homEquiv _ _
      (inv ((SimplicialObject.truncation n).map (Λ[m + 1, i]).ι) ≫ ((adj n).homEquiv _ _).symm t)
    have hφ : (Λ[m + 1, i]).ι ≫ φ = t := by
      rw [← Adjunction.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
    refine ⟨φ, fun j hj => ?_⟩
    rw [← horn.ι_ι i j hj, Category.assoc, hφ]
    exact hf.ι_desc j hj

/-- **Kan complexes are closed under isomorphism.** -/
theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [KanComplex Y] : KanComplex X := by
  rw [KanComplex.iff]
  intro m i f hf
  have hf' : horn.IsCompatible (fun j hj => f j hj ≫ e.hom) := by
    obtain _ | m := m
    · trivial
    · intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
  refine ⟨φ ≫ e.inv, fun j hj => ?_⟩
  rw [← Category.assoc, hφ, Category.assoc, e.hom_inv_id, Category.comp_id]

end CoskTest

namespace NerveKan

open CoskTest ComposableArrows

variable {G : Type u} [Groupoid.{u} G]

set_option backward.isDefEq.respectTransparency false in
lemma δ₀_mk₃ {X₀ X₁ X₂ X₃ : G} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    (nerve G).δ 0 (mk₃ f g h) = mk₂ g h := ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
lemma δ₁_mk₃ {X₀ X₁ X₂ X₃ : G} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    (nerve G).δ 1 (mk₃ f g h) = mk₂ (f ≫ g) h := ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
lemma δ₂_mk₃ {X₀ X₁ X₂ X₃ : G} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    (nerve G).δ 2 (mk₃ f g h) = mk₂ f (g ≫ h) := ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
lemma δ₃_mk₃ {X₀ X₁ X₂ X₃ : G} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    (nerve G).δ 3 (mk₃ f g h) = mk₂ f g := ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
lemma δ₀_mk₁ {X₀ X₁ : G} (f : X₀ ⟶ X₁) : (nerve G).δ 0 (mk₁ f) = mk₀ X₁ := ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
lemma δ₁_mk₁ {X₀ X₁ : G} (f : X₀ ⟶ X₁) : (nerve G).δ 1 (mk₁ f) = mk₀ X₀ := ext₀ rfl

lemma mk₀_inj {a b : G} (h : (mk₀ a : ComposableArrows G 0) = mk₀ b) : a = b :=
  congrArg (fun c : ComposableArrows G 0 => c.obj 0) h

lemma mk₁_inj {a b a' b' : G} {u : a ⟶ b} {v : a' ⟶ b'} (h : mk₁ u = mk₁ v) :
    ∃ (ha : a = a') (hb : b = b'), u = eqToHom ha ≫ v ≫ eqToHom hb.symm := by
  have ha : a = a' := congrArg (fun c : ComposableArrows G 1 => c.obj 0) h
  have hb : b = b' := congrArg (fun c : ComposableArrows G 1 => c.obj 1) h
  refine ⟨ha, hb, ?_⟩
  have := Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  simpa using this

/-- From a map out of a standard simplex to its simplex in the nerve. -/
abbrev sx {k : ℕ} (f : (Δ[k] : SSet.{u}) ⟶ nerve G) : ComposableArrows G k := yonedaEquiv f

lemma eq_of_sx {k : ℕ} {f g : (Δ[k] : SSet.{u}) ⟶ nerve G} (h : sx f = sx g) : f = g :=
  yonedaEquiv.injective h

lemma sx_δ {k : ℕ} (f : (Δ[k + 1] : SSet.{u}) ⟶ nerve G) (i : Fin (k + 2)) :
    sx (stdSimplex.δ i ≫ f) = (nerve G).δ i (sx f) :=
  stdSimplex.yonedaEquiv_δ_comp f i

lemma sx_symm {k : ℕ} (s : ComposableArrows G k) : sx (yonedaEquiv.symm s : (Δ[k] : SSet.{u}) ⟶ _) = s :=
  Equiv.apply_symm_apply _ _

/-- Inner horns, from the quasicategory structure. -/
lemma fill_inner {m : ℕ} {i : Fin (m + 3)} (h0 : 0 < i) (hn : i < Fin.last (m + 2))
    {f : ∀ j, j ≠ i → ((Δ[m + 1] : SSet.{u}) ⟶ nerve G)} (hf : horn.IsCompatible f) :
    ∃ φ : Δ[m + 2] ⟶ nerve G, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj := by
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn hf.desc
  refine ⟨σ, fun j hj => ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, ← hσ]
  exact hf.ι_desc j hj

/-- Dimension `1`. -/
lemma fill_one {Z : SSet.{u}} (i : Fin 2) (f : ∀ j, j ≠ i → ((Δ[0] : SSet.{u}) ⟶ Z)) :
    ∃ φ : Δ[1] ⟶ Z, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj := by
  fin_cases i
  · refine ⟨stdSimplex.σ 0 ≫ f 1 (by decide), fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · rw [← Category.assoc]
      exact (congrArg (· ≫ f 1 (by decide)) (stdSimplex.δ_comp_σ_succ (i := (0 : Fin 1)))).trans
        (Category.id_comp _)
  · refine ⟨stdSimplex.σ 0 ≫ f 0 (by decide), fun j hj => ?_⟩
    fin_cases j
    · rw [← Category.assoc]
      exact (congrArg (· ≫ f 0 (by decide)) (stdSimplex.δ_comp_σ_self (i := (0 : Fin 1)))).trans
        (Category.id_comp _)
    · exact absurd rfl hj

/-- `Λ[2, 0]`. -/
lemma fill_2_0 (f : ∀ j, j ≠ (0 : Fin 3) → ((Δ[1] : SSet.{u}) ⟶ nerve G)) (hf : horn.IsCompatible f) :
    ∃ φ : Δ[2] ⟶ nerve G, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj := by
  have hc := congrArg sx (hf 1 2 (by decide) (by decide) (by decide))
  obtain ⟨x, y, u, hu⟩ := mk₁_surjective (sx (f 2 (by decide)))
  obtain ⟨x', z, v, hv⟩ := mk₁_surjective (sx (f 1 (by decide)))
  rw [sx_δ, sx_δ, hu, hv] at hc
  change (nerve G).δ 1 (mk₁ v) = (nerve G).δ 1 (mk₁ u) at hc
  rw [δ₁_mk₁, δ₁_mk₁] at hc
  obtain rfl := mk₀_inj hc
  refine ⟨yonedaEquiv.symm (mk₂ u (inv u ≫ v)), fun j hj => ?_⟩
  apply eq_of_sx
  rw [sx_δ, sx_symm]
  fin_cases j
  · exact absurd rfl hj
  · change (nerve G).δ 1 (mk₂ u (inv u ≫ v)) = _
    rw [nerve.δ₁_mk₂_eq, IsIso.hom_inv_id_assoc]; exact hv.symm
  · change (nerve G).δ 2 (mk₂ u (inv u ≫ v)) = _
    rw [nerve.δ₂_mk₂_eq]; exact hu.symm

/-- `Λ[2, 2]`. -/
lemma fill_2_2 (f : ∀ j, j ≠ (2 : Fin 3) → ((Δ[1] : SSet.{u}) ⟶ nerve G)) (hf : horn.IsCompatible f) :
    ∃ φ : Δ[2] ⟶ nerve G, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj := by
  have hc := congrArg sx (hf 0 1 (by decide) (by decide) (by decide))
  obtain ⟨y, z, g, hg⟩ := mk₁_surjective (sx (f 0 (by decide)))
  obtain ⟨x, z', h, hh⟩ := mk₁_surjective (sx (f 1 (by decide)))
  rw [sx_δ, sx_δ, hg, hh] at hc
  change (nerve G).δ 0 (mk₁ g) = (nerve G).δ 0 (mk₁ h) at hc
  rw [δ₀_mk₁, δ₀_mk₁] at hc
  obtain rfl := mk₀_inj hc
  refine ⟨yonedaEquiv.symm (mk₂ (h ≫ inv g) g), fun j hj => ?_⟩
  apply eq_of_sx
  rw [sx_δ, sx_symm]
  fin_cases j
  · change (nerve G).δ 0 (mk₂ (h ≫ inv g) g) = _
    rw [nerve.δ₀_mk₂_eq]; exact hg.symm
  · change (nerve G).δ 1 (mk₂ (h ≫ inv g) g) = _
    rw [nerve.δ₁_mk₂_eq, Category.assoc, IsIso.inv_hom_id, Category.comp_id]; exact hh.symm
  · exact absurd rfl hj
/-- `Λ[3, 0]`. -/
lemma fill_3_0 (f : ∀ j, j ≠ (0 : Fin 4) → ((Δ[2] : SSet.{u}) ⟶ nerve G)) (hf : horn.IsCompatible f) :
    ∃ φ : Δ[3] ⟶ nerve G, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj := by
  have h12 := congrArg sx (hf 1 2 (by decide) (by decide) (by decide))
  have h13 := congrArg sx (hf 1 3 (by decide) (by decide) (by decide))
  have h23 := congrArg sx (hf 2 3 (by decide) (by decide) (by decide))
  obtain ⟨q0, q2, q3, a1, b1, hs1⟩ := mk₂_surjective (sx (f 1 (by decide)))
  obtain ⟨r0, r1, r3, a2, b2, hs2⟩ := mk₂_surjective (sx (f 2 (by decide)))
  obtain ⟨t0, t1, t2, a3, b3, hs3⟩ := mk₂_surjective (sx (f 3 (by decide)))
  rw [sx_δ, sx_δ, hs1, hs2] at h12
  rw [sx_δ, sx_δ, hs1, hs3] at h13
  rw [sx_δ, sx_δ, hs2, hs3] at h23
  change (nerve G).δ 1 (mk₂ a1 b1) = (nerve G).δ 1 (mk₂ a2 b2) at h12
  change (nerve G).δ 2 (mk₂ a1 b1) = (nerve G).δ 1 (mk₂ a3 b3) at h13
  change (nerve G).δ 2 (mk₂ a2 b2) = (nerve G).δ 2 (mk₂ a3 b3) at h23
  rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at h12
  rw [nerve.δ₂_mk₂_eq, nerve.δ₁_mk₂_eq] at h13
  rw [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h23
  obtain ⟨rfl, rfl, e23⟩ := mk₁_inj h23
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e23
  subst e23
  obtain ⟨rfl, rfl, e13⟩ := mk₁_inj h13
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e13
  subst e13
  obtain ⟨h0, rfl, e12⟩ := mk₁_inj h12
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] at e12
  have hb : b2 = b3 ≫ b1 := ((cancel_epi a2).1 e12).symm
  subst hb
  refine ⟨yonedaEquiv.symm (mk₃ a2 b3 b1), fun j hj => ?_⟩
  apply eq_of_sx
  rw [sx_δ, sx_symm]
  fin_cases j
  · exact absurd rfl hj
  · change (nerve G).δ 1 (mk₃ a2 b3 b1) = _
    rw [δ₁_mk₃]; exact hs1.symm
  · change (nerve G).δ 2 (mk₃ a2 b3 b1) = _
    rw [δ₂_mk₃]; exact hs2.symm
  · change (nerve G).δ 3 (mk₃ a2 b3 b1) = _
    rw [δ₃_mk₃]; exact hs3.symm

/-- `Λ[3, 3]`. -/
lemma fill_3_3 (f : ∀ j, j ≠ (3 : Fin 4) → ((Δ[2] : SSet.{u}) ⟶ nerve G)) (hf : horn.IsCompatible f) :
    ∃ φ : Δ[3] ⟶ nerve G, ∀ j hj, stdSimplex.δ j ≫ φ = f j hj := by
  have h01 := congrArg sx (hf 0 1 (by decide) (by decide) (by decide))
  have h02 := congrArg sx (hf 0 2 (by decide) (by decide) (by decide))
  have h12 := congrArg sx (hf 1 2 (by decide) (by decide) (by decide))
  obtain ⟨p1, p2, p3, a0, b0, hs0⟩ := mk₂_surjective (sx (f 0 (by decide)))
  obtain ⟨q0, q2, q3, a1, b1, hs1⟩ := mk₂_surjective (sx (f 1 (by decide)))
  obtain ⟨r0, r1, r3, a2, b2, hs2⟩ := mk₂_surjective (sx (f 2 (by decide)))
  rw [sx_δ, sx_δ, hs0, hs1] at h01
  rw [sx_δ, sx_δ, hs0, hs2] at h02
  rw [sx_δ, sx_δ, hs1, hs2] at h12
  change (nerve G).δ 0 (mk₂ a0 b0) = (nerve G).δ 0 (mk₂ a1 b1) at h01
  change (nerve G).δ 1 (mk₂ a0 b0) = (nerve G).δ 0 (mk₂ a2 b2) at h02
  change (nerve G).δ 1 (mk₂ a1 b1) = (nerve G).δ 1 (mk₂ a2 b2) at h12
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at h01
  rw [nerve.δ₁_mk₂_eq, nerve.δ₀_mk₂_eq] at h02
  rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at h12
  obtain ⟨rfl, rfl, e01⟩ := mk₁_inj h01
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e01
  subst e01
  obtain ⟨rfl, rfl, e02⟩ := mk₁_inj h02
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e02
  subst e02
  obtain ⟨rfl, h3, e12⟩ := mk₁_inj h12
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e12
  have ha : a1 = a2 ≫ a0 := (cancel_mono b0).1 (by rw [e12, Category.assoc])
  subst ha
  refine ⟨yonedaEquiv.symm (mk₃ a2 a0 b0), fun j hj => ?_⟩
  apply eq_of_sx
  rw [sx_δ, sx_symm]
  fin_cases j
  · change (nerve G).δ 0 (mk₃ a2 a0 b0) = _
    rw [δ₀_mk₃]; exact hs0.symm
  · change (nerve G).δ 1 (mk₃ a2 a0 b0) = _
    rw [δ₁_mk₃]; exact hs1.symm
  · change (nerve G).δ 2 (mk₃ a2 a0 b0) = _
    rw [δ₂_mk₃]; exact hs2.symm
  · exact absurd rfl hj

/-- **The nerve of a groupoid fills all horns of dimension `≤ 3`.** -/
theorem lowHornFill_nerve : LowHornFill (nerve G) 2 := by
  intro m hm i f hf
  obtain _ | _ | _ | m := m
  · exact fill_one i f
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact fill_2_0 f hf
    · exact fill_inner (m := 0) (by decide) (by decide) hf
    · exact fill_2_2 f hf
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    · exact fill_3_0 f hf
    · exact fill_inner (m := 1) (by decide) (by decide) hf
    · exact fill_inner (m := 1) (by decide) (by decide) hf
    · exact fill_3_3 f hf
  · omega

end NerveKan

open NerveKan CoskTest

/-- **The nerve of a groupoid is a Kan complex.** -/
instance kanComplex_nerve (G : Type u) [Groupoid.{u} G] : KanComplex (nerve G) := by
  have := kanComplex_cosk_trunc_of_lowHornFill (nerve G) 2 lowHornFill_nerve
  exact @kanComplex_of_iso _ _ (SimplicialObject.isoCoskOfIsCoskeletal (nerve G) 2) this

variable {Ω : Type u} [Field Ω] (X : AlgebraicGeometry.Scheme.{u})

end StableAdams.EtaleHomotopyType
