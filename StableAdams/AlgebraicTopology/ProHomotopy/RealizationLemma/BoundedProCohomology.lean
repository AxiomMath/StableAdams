module

public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.ProCohomology
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.Isomorphism
public import StableAdams.Algebra.Homology.TotalComplex.StaircaseBounded
public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.CochainToProCohomology
public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.Cochain
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.BoundedCochain
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pro-cohomological realization lemma with a degree bound

`ConstCoh.ProCohIso k α n` is the conjunction of its two halves, here named separately:
`ConstCoh.ProCohSurj k α n` (every class of `F j` comes from `G` after refinement) and
`ConstCoh.ProCohInj k α n` (a class of `G j` killed by `α_j^*` dies after refinement).

* `germSurjS_of_surj`, `germInjS_of_inj`, `proCohSurj_succ_of_germ`, `proCohInj_succ_of_germ` and
  their degree-`0` forms: the concrete germ statements, one half at a time.
* **`proCohSurj_diag_of_columns`**: if the columns of `ρ : A ⟶ B` satisfy `ProCohSurj` at every
  `(p, n)` with `p + n ≤ N` and `ProCohInj` at every `(p, n)` with `p + n ≤ N + 1`, then the diagonal
  satisfies `ProCohSurj` in degree `N`.
* **`proCohInj_diag_of_columns`**: if the columns satisfy `ProCohSurj` at `p + n < N` and
  `ProCohInj` at `p + n ≤ N`, then the diagonal satisfies `ProCohInj` in degree `N`.

These are the bounds of the spectral sequence of the double complex: surjectivity in total degree
`N` needs surjectivity of the `E₁`-terms in total degree `N` and injectivity in total degree `N + 1`.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite Simplicial SimplexCategory StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType

namespace ConstCoh

variable (k : Type u) [Field k] {J : Type v} [Category.{w} J]

/-- **The surjectivity half of `ProCohIso`.** -/
def ProCohSurj {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ) : Prop :=
  ∀ (j : J) (c : H k (F.obj j) n), ∃ (j' : J) (f : j' ⟶ j) (d : H k (G.obj j') n),
    Hmap k (α.app j') n d = Hmap k (F.map f) n c

/-- **The injectivity half of `ProCohIso`.** -/
def ProCohInj {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ) : Prop :=
  ∀ (j : J) (d : H k (G.obj j) n), Hmap k (α.app j) n d = 0 →
    ∃ (j' : J) (f : j' ⟶ j), Hmap k (G.map f) n d = 0

variable {k}

theorem proCohIso_iff_surj_inj {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ) :
    ProCohIso k α n ↔ ProCohSurj k α n ∧ ProCohInj k α n :=
  ⟨fun h => ⟨h.surj, h.inj⟩, fun h => ⟨h.1, h.2⟩⟩

end ConstCoh

namespace SheafCech

section germ

variable {k : Type} [Field k] {J : Type*} [Category J] {F G : J ⥤ SSet.{0}} {α : F ⟶ G}

theorem germSurjS_of_surj {m : ℕ} (h : ConstCoh.ProCohSurj k α (m + 1)) : GermSurjS k α m := by
  intro j φ hφ
  obtain ⟨j', f, d, hd⟩ := h j (cls ⟨φ, hφ⟩)
  obtain ⟨ϑ, rfl⟩ := cls_surj d
  rw [Hmap_cls, Hmap_cls, cls_eq_iff] at hd
  obtain ⟨z, hz⟩ := hd
  exact ⟨j', f, ϑ.1, z, ϑ.2, hz⟩

theorem germInjS_of_inj {m : ℕ} (h : ConstCoh.ProCohInj k α (m + 1)) : GermInjS k α m := by
  intro j ϑ ζ hϑ hζ
  obtain ⟨j', f, hf⟩ := h j (cls ⟨ϑ, hϑ⟩) (by
    rw [Hmap_cls, cls_eq_zero_iff]
    exact ⟨ζ, hζ⟩)
  rw [Hmap_cls, cls_eq_zero_iff] at hf
  obtain ⟨z, hz⟩ := hf
  exact ⟨j', f, z, hz⟩

theorem proCohSurj_succ_of_germ {m : ℕ} (hs : GermSurjS k α m) :
    ConstCoh.ProCohSurj k α (m + 1) := by
  intro j c
  obtain ⟨φ, rfl⟩ := cls_surj c
  obtain ⟨j', f, ϑ, ζ, hϑ, he⟩ := hs j φ.1 φ.2
  refine ⟨j', f, cls ⟨ϑ, hϑ⟩, ?_⟩
  rw [Hmap_cls, Hmap_cls, cls_eq_iff]
  exact ⟨ζ, he⟩

theorem proCohInj_succ_of_germ {m : ℕ} (hi : GermInjS k α m) :
    ConstCoh.ProCohInj k α (m + 1) := by
  intro j d hd
  obtain ⟨ϑ, rfl⟩ := cls_surj d
  rw [Hmap_cls, cls_eq_zero_iff] at hd
  obtain ⟨ζ, hζ⟩ := hd
  obtain ⟨j', f, ϑ', he⟩ := hi j ϑ.1 ζ ϑ.2 hζ
  refine ⟨j', f, ?_⟩
  rw [Hmap_cls, cls_eq_zero_iff]
  exact ⟨ϑ', he⟩

theorem germSurj0_of_surj (h : ConstCoh.ProCohSurj k α 0) : GermSurj0 k α := by
  intro j φ hφ
  obtain ⟨j', f, d, hd⟩ := h j (cls0 ⟨φ, hφ⟩)
  obtain ⟨ϑ, rfl⟩ := cls0_surj d
  rw [Hmap_cls0, Hmap_cls0] at hd
  exact ⟨j', f, ϑ.1, ϑ.2, (cls0_inj hd).symm⟩

theorem germInj0_of_inj (h : ConstCoh.ProCohInj k α 0) : GermInj0 k α := by
  intro j ϑ hϑ hρ
  obtain ⟨j', f, hf⟩ := h j (cls0 ⟨ϑ, hϑ⟩) (by rw [Hmap_cls0]; exact cls0_zero hρ)
  rw [Hmap_cls0] at hf
  exact ⟨j', f, cls0_eq_zero hf⟩

theorem proCohSurj_zero_of_germ (hs : GermSurj0 k α) : ConstCoh.ProCohSurj k α 0 := by
  intro j c
  obtain ⟨φ, rfl⟩ := cls0_surj c
  obtain ⟨j', f, ϑ, hϑ, he⟩ := hs j φ.1 φ.2
  refine ⟨j', f, cls0 ⟨ϑ, hϑ⟩, ?_⟩
  rw [Hmap_cls0, Hmap_cls0]
  congr 1
  exact Subtype.ext he.symm

theorem proCohInj_zero_of_germ (hi : GermInj0 k α) : ConstCoh.ProCohInj k α 0 := by
  intro j d hd
  obtain ⟨ϑ, rfl⟩ := cls0_surj d
  rw [Hmap_cls0] at hd
  obtain ⟨j', f, he⟩ := hi j ϑ.1 ϑ.2 (cls0_eq_zero hd)
  refine ⟨j', f, ?_⟩
  rw [Hmap_cls0]
  exact cls0_zero he

end germ

end SheafCech

namespace Diag

open Staircase ConstCoh

variable {k : Type} [Field k] {J : Type*} [Category J] {A B : J ⥤ Bis} (ρ : A ⟶ B)

section cols

variable {D : ℕ}

lemma colInj0Le (hI : ∀ p n, p + n ≤ D → ProCohInj k (Functor.whiskerRight ρ (colF p)) n) :
    ColInj0Le (dvA k B) (resA k B) (gρ k ρ) D := by
  intro j p hp y hy hg
  obtain ⟨j', f, hf⟩ := germInj0_of_inj (hI p 0 (by omega)) j y
    ((simpD_col k (B.obj j) p 0 y).trans hy) hg
  exact ⟨j', f, hf⟩

lemma colInjSLe (hI : ∀ p n, p + n ≤ D → ProCohInj k (Functor.whiskerRight ρ (colF p)) n) :
    ColInjSLe (dvA k A) (dvA k B) (resA k B) (gρ k ρ) D := by
  intro j p q hpq y x hy hg
  obtain ⟨j', f, y', hf⟩ := germInjS_of_inj (hI p (q + 1) (by omega)) j y x
    ((simpD_col k (B.obj j) p (q + 1) y).trans hy) (hg.trans (simpD_col k (A.obj j) p q x).symm)
  exact ⟨j', f, y', hf.trans (simpD_col k (B.obj j') p q y')⟩

lemma colSurj0Lt (hS : ∀ p n, p + n < D → ProCohSurj k (Functor.whiskerRight ρ (colF p)) n) :
    ColSurj0Lt (dvA k A) (dvA k B) (resA k A) (gρ k ρ) D := by
  intro j p hp x hx
  obtain ⟨j', f, y, hy, hf⟩ := germSurj0_of_surj (hS p 0 (by omega)) j x
    ((simpD_col k (A.obj j) p 0 x).trans hx)
  exact ⟨j', f, y, (simpD_col k (B.obj j') p 0 y).symm.trans hy, hf⟩

lemma colSurjSLt (hS : ∀ p n, p + n < D → ProCohSurj k (Functor.whiskerRight ρ (colF p)) n) :
    ColSurjSLt (dvA k A) (dvA k B) (resA k A) (gρ k ρ) D := by
  intro j p q hpq x hx
  obtain ⟨j', f, y, w, hy, hf⟩ := germSurjS_of_surj (hS p (q + 1) (by omega)) j x
    ((simpD_col k (A.obj j) p (q + 1) x).trans hx)
  exact ⟨j', f, y, w, (simpD_col k (B.obj j') p (q + 1) y).symm.trans hy,
    hf.trans (congrArg (fun t => _ + t) (simpD_col k (A.obj j') p q w))⟩

end cols

/-- **The bounded realization lemma, surjectivity half.** -/
theorem proCohSurj_diag_of_columns (N : ℕ)
    (hS : ∀ p n, p + n ≤ N → ProCohSurj k (Functor.whiskerRight ρ (colF p)) n)
    (hI : ∀ p n, p + n ≤ N + 1 → ProCohInj k (Functor.whiskerRight ρ (colF p)) n) :
    ProCohSurj k (Functor.whiskerRight ρ diagF) N := by
  have hS' : ∀ p n, p + n < N + 1 → ProCohSurj k (Functor.whiskerRight ρ (colF p)) n :=
    fun p n h => hS p n (by omega)
  have hI0 := colInj0Le ρ hI
  have hIS := colInjSLe ρ hI
  have hS0 := colSurj0Lt ρ hS'
  have hSS := colSurjSLt ρ hS'
  cases N with
  | zero =>
    refine proCohSurj_zero_of_germ (fun j φ hφ => ?_)
    obtain ⟨j', f, ϑ, hϑ, he⟩ := diagSurj0Le ρ hI0 hIS hS0 hSS le_rfl φ
      ((simpD_diag k (A.obj j) 0 φ).symm.trans hφ)
    exact ⟨j', f, ϑ, (simpD_diag k (B.obj j') 0 ϑ).trans hϑ, he⟩
  | succ m =>
    refine proCohSurj_succ_of_germ (fun j φ hφ => ?_)
    obtain ⟨j', f, ϑ, ζ, hϑ, he⟩ := diagSurjSLe ρ hI0 hIS hS0 hSS le_rfl φ
      ((simpD_diag k (A.obj j) (m + 1) φ).symm.trans hφ)
    exact ⟨j', f, ϑ, ζ, (simpD_diag k (B.obj j') (m + 1) ϑ).trans hϑ,
      he.trans (congrArg (fun t => _ + t) (simpD_diag k (A.obj j') m ζ).symm)⟩

/-- **The bounded realization lemma, injectivity half.** -/
theorem proCohInj_diag_of_columns (N : ℕ)
    (hS : ∀ p n, p + n < N → ProCohSurj k (Functor.whiskerRight ρ (colF p)) n)
    (hI : ∀ p n, p + n ≤ N → ProCohInj k (Functor.whiskerRight ρ (colF p)) n) :
    ProCohInj k (Functor.whiskerRight ρ diagF) N := by
  have hI0 := colInj0Le ρ hI
  have hIS := colInjSLe ρ hI
  have hS0 := colSurj0Lt ρ hS
  have hSS := colSurjSLt ρ hS
  cases N with
  | zero =>
    refine proCohInj_zero_of_germ (fun j ϑ hϑ hρ => ?_)
    obtain ⟨j', f, he⟩ := diagInj0Le ρ hI0 hIS hS0 hSS ϑ
      ((simpD_diag k (B.obj j) 0 ϑ).symm.trans hϑ) hρ
    exact ⟨j', f, he⟩
  | succ m =>
    refine proCohInj_succ_of_germ (fun j ϑ ζ hϑ hζ => ?_)
    obtain ⟨j', f, ϑ', he⟩ := diagInjSLe ρ hI0 hIS hS0 hSS le_rfl ϑ ζ
      ((simpD_diag k (B.obj j) (m + 1) ϑ).symm.trans hϑ) (hζ.trans (simpD_diag k (A.obj j) m ζ))
    exact ⟨j', f, ϑ', he.trans (simpD_diag k (B.obj j') m ϑ').symm⟩

end Diag

end StableAdams.EtaleHomotopyType
