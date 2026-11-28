module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.Morphisms.CechTerm

@[expose] public section

/-!
# Wide pullbacks of affine families over a separated base are affine

For `X` separated and `t i : T i ⟶ X` (`i : Fin (n+1)`) with every `T i` affine, the wide pullback
`widePullback X T t` is affine (`isAffine_widePullback`). The proof inducts on `n` through
`wpSuccIso : widePullback X T t ≅ pullback (base of the first n+1) (t (last))`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable {X : Scheme.{u}}

lemma wp_hom_ext {n : ℕ} {T : Fin (n + 1) → Scheme.{u}} {t : ∀ i, T i ⟶ X} {Z : Scheme.{u}}
    {a b : Z ⟶ widePullback X T t} (h : ∀ i, a ≫ WidePullback.π t i = b ≫ WidePullback.π t i) :
    a = b := by
  apply WidePullback.hom_ext
  · exact h
  · rw [← WidePullback.π_arrow t 0, ← Category.assoc, ← Category.assoc, h 0]

/-- Splitting off the last factor. -/
def wpSuccIso (n : ℕ) (T : Fin (n + 2) → Scheme.{u}) (t : ∀ i, T i ⟶ X) :
    widePullback X T t ≅
      pullback (WidePullback.base fun i : Fin (n + 1) => t i.castSucc) (t (Fin.last _)) where
  hom := pullback.lift
    (WidePullback.lift (WidePullback.base t) (fun i => WidePullback.π t i.castSucc)
      (fun i => WidePullback.π_arrow _ _))
    (WidePullback.π t (Fin.last _)) (by rw [WidePullback.lift_base, WidePullback.π_arrow])
  inv := WidePullback.lift (pullback.fst _ _ ≫ WidePullback.base _)
    (Fin.lastCases (motive := fun i => pullback (WidePullback.base fun i : Fin (n + 1) =>
      t i.castSucc) (t (Fin.last _)) ⟶ T i) (pullback.snd _ _)
      fun i => pullback.fst _ _ ≫ WidePullback.π _ i)
    (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.lastCases_last, ← pullback.condition]
      · rw [Fin.lastCases_castSucc, Category.assoc, WidePullback.π_arrow])
  hom_inv_id := by
    refine wp_hom_ext fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Category.assoc, WidePullback.lift_π, Fin.lastCases_last, pullback.lift_snd,
        Category.id_comp]
    · rw [Category.assoc, WidePullback.lift_π, Fin.lastCases_castSucc, pullback.lift_fst_assoc,
        WidePullback.lift_π, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · refine wp_hom_ext fun i => ?_
      rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, WidePullback.lift_π,
        WidePullback.lift_π, Fin.lastCases_castSucc, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, WidePullback.lift_π, Fin.lastCases_last,
        Category.id_comp]

/-- The one-factor wide pullback. -/
def wpZeroIso (T : Fin 1 → Scheme.{u}) (t : ∀ i, T i ⟶ X) : widePullback X T t ≅ T 0 where
  hom := WidePullback.π t 0
  inv := WidePullback.lift (t 0)
    (fun i => (Fin.fin_one_eq_zero i).symm ▸ 𝟙 (T 0)) (fun i => by
      obtain rfl := Fin.fin_one_eq_zero i; exact Category.id_comp _)
  hom_inv_id := by
    refine wp_hom_ext fun i => ?_
    obtain rfl := Fin.fin_one_eq_zero i
    rw [Category.assoc, WidePullback.lift_π, Category.id_comp]
    exact Category.comp_id _
  inv_hom_id := WidePullback.lift_π _ _ _ _ _

/-- **Wide pullbacks of affine families over a separated base are affine.** -/
theorem isAffine_widePullback [X.IsSeparated] : ∀ (n : ℕ) (T : Fin (n + 1) → Scheme.{u})
    (t : ∀ i, T i ⟶ X), (∀ i, IsAffine (T i)) → IsAffine (widePullback X T t)
  | 0, T, t, hT => by
    haveI := hT 0
    exact isAffine_of_isAffineHom (wpZeroIso T t).hom
  | n + 1, T, t, hT => by
    haveI := isAffine_widePullback n (fun i => T i.castSucc) (fun i => t i.castSucc) fun i => hT _
    haveI := hT (Fin.last _)
    haveI := isAffineHom_of_isAffine_of_isSeparated (t (Fin.last (n + 1)))
    exact isAffine_of_isAffineHom (wpSuccIso n T t).hom

end StableAdams.EtaleHomotopyType
