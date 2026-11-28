module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.Coskeleton
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.RelativeMatchingMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coskeletal filler

For `k ≤ r`, a tuple `z : Fin (r+2) → (cosk ε k)_r` of compatible faces (`StepLemma.Compat`) over
one point of `T` has a unique filler `F z ∈ (cosk ε k)_{r+1}`: every operator `θ : ⦋j⦌ ⟶ ⦋r+1⦌`
with `j ≤ k` misses some vertex `i` and factors as `θ' ≫ δ i`, and `F z ⟨j, θ⟩ = z_i ⟨j, θ'⟩`.

* `indep`: this does not depend on the factorization (`θ₁ ≫ δ a = θ₂ ≫ δ b` ⇒ the two entries
  agree), by the double factorization through `δ_comp_δ` and the compatibility of the faces;
* `filler`, `fc_filler` (its faces are `z`), `filler_fc` (`F (faces y) = y`); its entries `fillAmb`
  are continuous in the faces (`continuous_fillAmb`);
* `fc_injective`: hence the matching map of `cosk ε k` is injective above level `k`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace Cosk

open StepLemma

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
  (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

lemma fc_apply {k r : ℕ} (i : Fin (r + 2)) (y : (cosk ε k).obj (op ⦋r + 1⦌)) (p : Idx k r) :
    (fc (cosk ε k) i y).1 p = y.1 ⟨p.1, p.2 ≫ SimplexCategory.δ i⟩ := rfl

variable {k r : ℕ} (hkr : k ≤ r)

include hkr in
lemma exists_missing (p : Idx k (r + 1)) : ∃ i : Fin (r + 2), ∀ x, p.2.toOrderHom x ≠ i := by
  by_contra h
  push Not at h
  have hs : Function.Surjective p.2.toOrderHom := fun i => by
    obtain ⟨x, hx⟩ := h i
    exact ⟨x, hx⟩
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at this
  have := p.1.2
  omega

/-- A vertex missed by `θ`. -/
def miss (p : Idx k (r + 1)) : Fin (r + 2) := (exists_missing hkr p).choose

lemma miss_spec (p : Idx k (r + 1)) : ∀ x, p.2.toOrderHom x ≠ miss hkr p :=
  (exists_missing hkr p).choose_spec

/-- The factorization `θ = fac θ ≫ δ (miss θ)`. -/
def fac (p : Idx k (r + 1)) : ⦋p.1.val⦌ ⟶ ⦋r⦌ :=
  (SimplexCategory.eq_comp_δ_of_not_surjective' p.2 (miss hkr p) (miss_spec hkr p)).choose

lemma fac_spec (p : Idx k (r + 1)) : p.2 = fac hkr p ≫ SimplexCategory.δ (miss hkr p) :=
  (SimplexCategory.eq_comp_δ_of_not_surjective' p.2 (miss hkr p) (miss_spec hkr p)).choose_spec

variable (z : Fin (r + 2) → (cosk ε k).obj (op ⦋r⦌)) (hz : Compat (cosk ε k) r z)

include hz in
lemma indep_lt {j : Fin (k + 1)} {a b : Fin (r + 2)} (hab : a < b) {θ₁ θ₂ : ⦋j.val⦌ ⟶ ⦋r⦌}
    (h : θ₁ ≫ SimplexCategory.δ a = θ₂ ≫ SimplexCategory.δ b) :
    (z a).1 ⟨j, θ₁⟩ = (z b).1 ⟨j, θ₂⟩ := by
  cases r with
  | zero =>
    exfalso
    have h1 := congrArg (fun φ => (φ.toOrderHom 0 : Fin 2)) h
    have ha : ((SimplexCategory.δ a).toOrderHom (θ₁.toOrderHom 0) : Fin 2) ≠ a :=
      Fin.succAbove_ne a _
    have hb : ((SimplexCategory.δ b).toOrderHom (θ₂.toOrderHom 0) : Fin 2) ≠ b :=
      Fin.succAbove_ne b _
    change (SimplexCategory.δ a).toOrderHom (θ₁.toOrderHom 0) =
      (SimplexCategory.δ b).toOrderHom (θ₂.toOrderHom 0) at h1
    rw [h1] at ha
    have hlt := Fin.lt_def.1 hab
    have h2 := Fin.val_ne_of_ne ha
    have h3 := Fin.val_ne_of_ne hb
    have h4 : ((SimplexCategory.δ b).toOrderHom (θ₂.toOrderHom 0)).val < 2 :=
      ((SimplexCategory.δ b).toOrderHom (θ₂.toOrderHom 0)).isLt
    have h5 : b.val < 2 := b.isLt
    omega
  | succ p =>
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hab)
    obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hab)
    have hab' : a' ≤ b' := Fin.castSucc_lt_succ_iff.1 hab
    have hθ₁ : ∀ x, θ₁.toOrderHom x ≠ b' := by
      intro x hx
      have h1 := congrArg (fun φ => φ.toOrderHom x) h
      change (SimplexCategory.δ a'.castSucc).toOrderHom (θ₁.toOrderHom x) =
        (SimplexCategory.δ b'.succ).toOrderHom (θ₂.toOrderHom x) at h1
      rw [hx] at h1
      have e : (SimplexCategory.δ a'.castSucc).toOrderHom b' = b'.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hab')
      rw [e] at h1
      exact Fin.succAbove_ne b'.succ (θ₂.toOrderHom x) h1.symm
    obtain ⟨ψ, hψ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ₁ b' hθ₁
    have h2 : θ₂ = ψ ≫ SimplexCategory.δ a' := by
      rw [← cancel_mono (SimplexCategory.δ b'.succ), ← h, hψ, Category.assoc, Category.assoc,
        SimplexCategory.δ_comp_δ hab']
    rw [hψ, h2]
    exact (congrArg (fun y : (cosk ε k).obj (op ⦋p⦌) => y.1 ⟨j, ψ⟩) (hz a' b' hab')).symm

include hz in
/-- **Independence of the factorization.** -/
lemma indep {j : Fin (k + 1)} {a b : Fin (r + 2)} {θ₁ θ₂ : ⦋j.val⦌ ⟶ ⦋r⦌}
    (h : θ₁ ≫ SimplexCategory.δ a = θ₂ ≫ SimplexCategory.δ b) :
    (z a).1 ⟨j, θ₁⟩ = (z b).1 ⟨j, θ₂⟩ := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact indep_lt ε z hz hab h
  · rw [cancel_mono] at h
    rw [h]
  · exact (indep_lt ε z hz hab h.symm).symm

/-- The filler entries. -/
def fillAmb : Amb (Y := Y) k (r + 1) := fun p => (z (miss hkr p)).1 ⟨p.1, fac hkr p⟩

variable (hv : ∀ a b, (aug ε k).app _ (z a) = (aug ε k).app _ (z b))

include hz in
lemma fillAmb_eq {p : Idx k (r + 1)} {a : Fin (r + 2)} {θ : ⦋p.1.val⦌ ⟶ ⦋r⦌}
    (h : p.2 = θ ≫ SimplexCategory.δ a) : fillAmb ε hkr z p = (z a).1 ⟨p.1, θ⟩ :=
  indep ε z hz ((fac_spec hkr p).symm.trans h)

include hz hv in
lemma fillAmb_mem : fillAmb ε hkr z ∈ Fam ε k (r + 1) := by
  refine ⟨fun j j' α θ => ?_, fun θ θ' => ?_⟩
  · change Y.map α.op ((z (miss hkr ⟨j, θ⟩)).1 ⟨j, fac hkr ⟨j, θ⟩⟩) = fillAmb ε hkr z ⟨j', α ≫ θ⟩
    rw [fam_map ε (z _).2]
    refine (fillAmb_eq ε hkr z hz (p := ⟨j', α ≫ θ⟩) (a := miss hkr ⟨j, θ⟩)
      (θ := α ≫ fac hkr ⟨j, θ⟩) ?_).symm
    change α ≫ θ = (α ≫ fac hkr ⟨j, θ⟩) ≫ SimplexCategory.δ (miss hkr ⟨j, θ⟩)
    rw [Category.assoc, ← fac_spec hkr ⟨j, θ⟩]
  · change ε.app _ ((z (miss hkr ⟨0, θ⟩)).1 ⟨0, fac hkr ⟨0, θ⟩⟩) =
      ε.app _ ((z (miss hkr ⟨0, θ'⟩)).1 ⟨0, fac hkr ⟨0, θ'⟩⟩)
    exact ((z _).2.2 (fac hkr ⟨0, θ⟩) (SimplexCategory.const _ _ 0)).trans
      ((hv _ _).trans ((z _).2.2 (SimplexCategory.const _ _ 0) (fac hkr ⟨0, θ'⟩)))

/-- **The filler.** -/
def filler : (cosk ε k).obj (op ⦋r + 1⦌) := ⟨fillAmb ε hkr z, fillAmb_mem ε hkr z hz hv⟩

include hz in
/-- **The faces of the filler are the given faces.** -/
lemma fc_filler (i : Fin (r + 2)) : fc (cosk ε k) i (filler ε hkr z hz hv) = z i := by
  apply Subtype.ext
  funext p
  exact fillAmb_eq ε hkr z hz rfl

/-- **The filler of the faces of a point is the point.** -/
lemma filler_fc (y : (cosk ε k).obj (op ⦋r + 1⦌)) (hz' : Compat (cosk ε k) r fun i => fc (cosk ε k) i y)
    (hv' : ∀ a b, (aug ε k).app _ (fc (cosk ε k) a y) = (aug ε k).app _ (fc (cosk ε k) b y)) :
    filler ε hkr (fun i => fc (cosk ε k) i y) hz' hv' = y := by
  apply Subtype.ext
  funext p
  change y.1 ⟨p.1, fac hkr p ≫ SimplexCategory.δ (miss hkr p)⟩ = y.1 p
  rw [← fac_spec hkr p]

lemma aug_fc (i : Fin (r + 2)) (y : (cosk ε k).obj (op ⦋r + 1⦌)) :
    (aug ε k).app _ (fc (cosk ε k) i y) = (aug ε k).app _ y := by
  have := ConcreteCategory.congr_hom ((aug ε k).naturality (SimplexCategory.δ i).op) y
  exact this.trans rfl

include hkr in
/-- **The matching map of `cosk ε k` is injective above level `k`.** -/
lemma fc_injective {y y' : (cosk ε k).obj (op ⦋r + 1⦌)}
    (h : ∀ i, fc (cosk ε k) i y = fc (cosk ε k) i y') : y = y' := by
  have hv : ∀ a b, (aug ε k).app _ (fc (cosk ε k) a y) = (aug ε k).app _ (fc (cosk ε k) b y) :=
    fun a b => (aug_fc ε a y).trans (aug_fc ε b y).symm
  have hv' : ∀ a b, (aug ε k).app _ (fc (cosk ε k) a y') = (aug ε k).app _ (fc (cosk ε k) b y') :=
    fun a b => (aug_fc ε a y').trans (aug_fc ε b y').symm
  rw [← filler_fc ε hkr y (compat_faces _ r y) hv, ← filler_fc ε hkr y' (compat_faces _ r y') hv']
  have e : (fun i => fc (cosk ε k) i y) = fun i => fc (cosk ε k) i y' := funext h
  apply Subtype.ext
  funext p
  change (fc (cosk ε k) (miss hkr p) y).1 _ = (fc (cosk ε k) (miss hkr p) y').1 _
  rw [h]

/-- **The filler is continuous in the faces.** -/
lemma continuous_fillAmb : Continuous fun z : Fin (r + 2) → (cosk ε k).obj (op ⦋r⦌) =>
    fillAmb ε hkr z :=
  continuous_pi fun p => (continuous_apply _).comp
    (continuous_subtype_val.comp (continuous_apply (miss hkr p)))

end Cosk

end StableAdams.EtaleHomotopyType
