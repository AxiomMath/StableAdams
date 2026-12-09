module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.ExtensionStage
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extensions and pointed homotopies along `η_X : X → L_S X`

Results that need no hypothesis on
`X`, stated with ordinary continuous maps and Mathlib's `HomotopyRel`:

* `exists_extension`: every pointed `f : X → Z` into an `S`-local `Z` extends strictly over `η_X`;
* `exists_homotopyRel_extension`: a pointed homotopy between `g₁ ∘ η_X` and `g₂ ∘ η_X` extends
  strictly to a pointed homotopy between `g₁` and `g₂`;
* `bijective_restrictClass`: restriction `[L_S X, Z]_* → [X, Z]_*` is a bijection of pointed
  homotopy classes (`CompactTest.PtHomotopyClasses`).
-/

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree
open ContinuousMap

noncomputable section

universe u x

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality

variable (S : Submonoid ℤ) {Z : Type x} [TopologicalSpace Z] (z₀ : Z) (X : PtSp.{u})

/-- The empty family over `∂I^0 = ∅`. -/
def emptyFamily (W : Type*) [TopologicalSpace W] : C(W × cubeBoundary 0, Z) :=
  ⟨fun p => isEmptyElim p.2, continuous_of_const fun p => isEmptyElim p.2⟩

/-- **Existence of extensions.** If `Z` is `S`-local in higher degrees, every pointed map
`f : X → Z` extends along `η_X` to a pointed map `L_S X → Z`. -/
theorem exists_extension (hZ : IsSLocalHigh S z₀) (f : C(X.carrier, Z)) (hf : f X.base = z₀) :
    ∃ g : C(LS.{u} S X, Z), g (lsBase.{u} S X) = z₀ ∧ g.comp (eta.{u} S X) = f := by
  obtain ⟨F, hFη, -, hF0⟩ := exists_family_ext.{u} S z₀ hZ X 0 (emptyFamily (LS.{u} S X))
    (f.comp ContinuousMap.fst) (fun _ => hf) (fun _ t => isEmptyElim t)
  refine ⟨F.comp ⟨fun l => (l, cube0), continuous_id.prodMk continuous_const⟩, hF0 cube0, ?_⟩
  ext x
  exact hFη x cube0

/-- The constant path `s ↦ (s)` from `I` to `I^1`. -/
def toCube1 : C(unitInterval, Cube 1) := ⟨fun s _ => s, continuous_pi fun _ => continuous_id⟩

theorem mem_cubeBoundary_one (t : cubeBoundary 1) : t.1 0 = 0 ∨ t.1 0 = 1 := by
  obtain ⟨i, hi⟩ := t.2
  rwa [Subsingleton.elim i 0] at hi

theorem unitInterval_one_ne_zero : (1 : unitInterval) ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  norm_num at this

/-- **Strict extension of pointed homotopies.** If `Z` is `S`-local in higher degrees and
`g₁, g₂ : L_S X → Z` are pointed maps, every pointed homotopy `K` from `g₁ ∘ η_X` to `g₂ ∘ η_X`
extends along `η_X` to a pointed homotopy `K'` from `g₁` to `g₂`. -/
theorem exists_homotopyRel_extension (hZ : IsSLocalHigh S z₀) (g₁ g₂ : C(LS.{u} S X, Z))
    (h₁ : g₁ (lsBase.{u} S X) = z₀)
    (K : HomotopyRel (g₁.comp (eta.{u} S X)) (g₂.comp (eta.{u} S X)) {X.base}) :
    ∃ K' : HomotopyRel g₁ g₂ {lsBase.{u} S X}, ∀ t x, K' (t, eta.{u} S X x) = K (t, x) := by
  classical
  let H : C(X.carrier × Cube 1, Z) :=
    ⟨fun p => K (p.2 0, p.1), K.continuous.comp
      (((continuous_apply 0).comp continuous_snd).prodMk continuous_fst)⟩
  have hH : ∀ t, H (X.base, t) = z₀ := fun t => (K.eq_fst (t 0) rfl).trans h₁
  have hc : Continuous fun p : LS.{u} S X × cubeBoundary 1 => p.2.1 0 :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  have hAeq : {p : LS.{u} S X × cubeBoundary 1 | p.2.1 0 = 0} =
      {p : LS.{u} S X × cubeBoundary 1 | p.2.1 0 = 1}ᶜ := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    rcases mem_cubeBoundary_one p.2 with h | h
    · simp [h, unitInterval_one_ne_zero.symm]
    · simp [h]
  have hA : IsClopen {p : LS.{u} S X × cubeBoundary 1 | p.2.1 0 = 0} := by
    refine ⟨isClosed_eq hc continuous_const, ?_⟩
    rw [hAeq]
    exact (isClosed_eq hc continuous_const).isOpen_compl
  let G : C(LS.{u} S X × cubeBoundary 1, Z) :=
    ⟨fun p => if p.2.1 0 = 0 then g₁ p.1 else g₂ p.1,
      continuous_if (fun a ha => by rw [hA.frontier_eq] at ha; exact ha.elim)
        (g₁.continuous.comp continuous_fst).continuousOn
        (g₂.continuous.comp continuous_fst).continuousOn⟩
  have hGH : ∀ (x : X.carrier) (t : cubeBoundary 1), H (x, t.1) = G (eta.{u} S X x, t) := by
    intro x t
    change K (t.1 0, x) = if t.1 0 = 0 then g₁ (eta.{u} S X x) else g₂ (eta.{u} S X x)
    rcases mem_cubeBoundary_one t with h | h
    · rw [ite_eq_left h, h, K.apply_zero]; rfl
    · rw [ite_eq_right (by rw [h]; exact unitInterval_one_ne_zero), h, K.apply_one]; rfl
  obtain ⟨F, hFη, hFb, hF0⟩ := exists_family_ext.{u} S z₀ hZ X 1 G H hH hGH
  have hb0 : toCube1 0 ∈ cubeBoundary 1 := ⟨0, Or.inl rfl⟩
  have hb1 : toCube1 1 ∈ cubeBoundary 1 := ⟨0, Or.inr rfl⟩
  refine ⟨{ toFun := fun q => F (q.2, toCube1 q.1)
            continuous_toFun := F.continuous.comp
              (continuous_snd.prodMk (toCube1.continuous.comp continuous_fst))
            map_zero_left := fun l => (hFb l ⟨_, hb0⟩).trans (ite_eq_left rfl)
            map_one_left := fun l => (hFb l ⟨_, hb1⟩).trans
              (ite_eq_right unitInterval_one_ne_zero)
            prop' := fun t l hl => by
              rw [Set.mem_singleton_iff] at hl
              subst hl
              exact (hF0 _).trans h₁.symm }, fun t x => hFη x (toCube1 t)⟩

/-- **Injectivity on pointed homotopy classes.** For `S`-local `Z`, pointed maps
`g₁, g₂ : L_S X → Z` with `g₁ ∘ η_X ≃ g₂ ∘ η_X` rel basepoint are homotopic rel basepoint. -/
theorem homotopicRel_of_comp_eta (hZ : IsSLocalHigh S z₀) {g₁ g₂ : C(LS.{u} S X, Z)}
    (h₁ : g₁ (lsBase.{u} S X) = z₀)
    (h : HomotopicRel (g₁.comp (eta.{u} S X)) (g₂.comp (eta.{u} S X)) {X.base}) :
    HomotopicRel g₁ g₂ {lsBase.{u} S X} := by
  obtain ⟨K⟩ := h
  obtain ⟨K', -⟩ := exists_homotopyRel_extension.{u} S z₀ X hZ g₁ g₂ h₁ K
  exact ⟨K'⟩

variable {X} in
/-- Precomposition of a pointed homotopy with a pointed map. -/
def HomotopyRel.precomp {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {g₁ g₂ : C(Y, Z)}
    (K : HomotopyRel g₁ g₂ {y₀}) (f : C(X.carrier, Y)) (hf : f X.base = y₀) :
    HomotopyRel (g₁.comp f) (g₂.comp f) {X.base} where
  toHomotopy := K.toHomotopy.compContinuousMap f
  prop' t x hx := by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    change K (t, f X.base) = g₁ (f X.base)
    rw [hf]
    exact K.eq_fst t rfl

/-- **Restriction of pointed homotopy classes** `[L_S X, Z]_* → [X, Z]_*`, `[g] ↦ [g ∘ η_X]`. -/
def restrictClass :
    PtHomotopyClasses (lsBase.{u} S X) z₀ → PtHomotopyClasses X.base z₀ :=
  Quotient.map (fun g => ⟨g.1.comp (eta.{u} S X), g.2⟩)
    fun _ _ ⟨K⟩ => ⟨HomotopyRel.precomp K (eta.{u} S X) (eta_base.{u} S X)⟩

theorem restrictClass_mk (g : {g : C(LS.{u} S X, Z) // g (lsBase.{u} S X) = z₀}) :
    restrictClass.{u} S z₀ X ⟦g⟧ = ⟦⟨g.1.comp (eta.{u} S X), g.2⟩⟧ := rfl

/-- **Bijection on pointed homotopy classes.** For `S`-local `Z` (in higher degrees), restriction
along `η_X` is a bijection `[L_S X, Z]_* → [X, Z]_*`, for every pointed space `X`. -/
theorem bijective_restrictClass (hZ : IsSLocalHigh S z₀) :
    Function.Bijective (restrictClass.{u} S z₀ X) := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h g₁ => ?_
    induction b using Quotient.inductionOn with | h g₂ => ?_
    exact Quotient.sound (homotopicRel_of_comp_eta.{u} S z₀ X hZ g₁.2 (Quotient.exact hab))
  · intro b
    induction b using Quotient.inductionOn with | h f => ?_
    obtain ⟨g, hg0, hg⟩ := exists_extension.{u} S z₀ X hZ f.1 f.2
    exact ⟨⟦⟨g, hg0⟩⟧, congrArg (fun φ => (⟦φ⟧ : PtHomotopyClasses X.base z₀))
      (Subtype.ext hg)⟩

end StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
