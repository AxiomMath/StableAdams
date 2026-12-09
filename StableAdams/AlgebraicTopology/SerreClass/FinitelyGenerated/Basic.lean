module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite generation of abelian groups: the Serre-class closure used by the finite-generation theorem

Finite generation is `AddGroup.FG` of the underlying abelian group, which is ring-agnostic and
universe-polymorphic; `Module.Finite ℤ` is the same condition (`Module.Finite.iff_addGroup_fg`).

* `fg_of_injective`, `fg_of_surjective`, `fg_of_addEquiv`, `fg_of_exact` (extensions):
  the Serre-class axioms for finitely generated abelian groups;
* in `ModuleCat R` for an arbitrary ring `R`: `fg_X₂_of_exact` (the middle term of an exact
  `X₁ → X₂ → X₃` with finitely generated outer terms), and `fg_homology_of_fg` (the homology of a
  short complex is a subquotient of its middle term);
* for a short exact sequence of complexes in `ModuleCat R`: `fg_homology_X₂` and
  `fg_homology_X₃` from the homology long exact sequence, the last including degree `0` of an
  `ℕ`-graded chain complex.
-/

open CategoryTheory Limits

universe u v

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

section Groups

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem fg_iff_moduleFinite : AddGroup.FG A ↔ Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.symm

theorem fg_of_injective (f : A →+ B) (hf : Function.Injective f) (hB : AddGroup.FG B) :
    AddGroup.FG A := by
  rw [fg_iff_moduleFinite] at hB ⊢
  exact Module.Finite.of_injective f.toIntLinearMap hf

theorem fg_of_surjective (f : A →+ B) (hf : Function.Surjective f) (hA : AddGroup.FG A) :
    AddGroup.FG B := by
  rw [fg_iff_moduleFinite] at hA ⊢
  exact Module.Finite.of_surjective f.toIntLinearMap hf

theorem fg_of_addEquiv (e : A ≃+ B) (hA : AddGroup.FG A) : AddGroup.FG B :=
  fg_of_surjective e.toAddMonoidHom e.surjective hA

theorem fg_iff_of_addEquiv (e : A ≃+ B) : AddGroup.FG A ↔ AddGroup.FG B :=
  ⟨fg_of_addEquiv e, fg_of_addEquiv e.symm⟩

theorem fg_of_subsingleton [Subsingleton A] : AddGroup.FG A := by
  rw [fg_iff_moduleFinite]; infer_instance

/-- **Extensions.** If `A → B → C` is exact at `B` and `A`, `C` are finitely generated, so is `B`. -/
theorem fg_of_exact (f : A →+ B) (g : B →+ C) (hgf : ∀ a, g (f a) = 0)
    (hfg : ∀ b, g b = 0 → ∃ a, f a = b) (hA : AddGroup.FG A) (hC : AddGroup.FG C) :
    AddGroup.FG B := by
  rw [fg_iff_moduleFinite] at hA hC ⊢
  have hmap : ((⊤ : Submodule ℤ B).map g.toIntLinearMap).FG := by
    have : Module.Finite ℤ ((⊤ : Submodule ℤ B).map g.toIntLinearMap) := inferInstance
    exact (Module.Finite.iff_fg).1 this
  have hker : ((⊤ : Submodule ℤ B) ⊓ LinearMap.ker g.toIntLinearMap).FG := by
    have e : (⊤ : Submodule ℤ B) ⊓ LinearMap.ker g.toIntLinearMap =
        (⊤ : Submodule ℤ A).map f.toIntLinearMap := by
      ext b
      simp only [Submodule.mem_inf, Submodule.mem_top, true_and, LinearMap.mem_ker,
        Submodule.mem_map, AddMonoidHom.coe_toIntLinearMap]
      exact ⟨fun hb => hfg b hb, by rintro ⟨a, -, rfl⟩; exact hgf a⟩
    rw [e]
    exact Submodule.FG.map _ (Module.Finite.fg_top)
  have := Submodule.fg_of_fg_map_of_fg_inf_ker g.toIntLinearMap hmap hker
  exact ⟨this⟩

end Groups

section ModuleCat

variable {R : Type u} [Ring R]

/-- Finite generation of the carrier of a `ModuleCat` object. -/
abbrev FGM (M : ModuleCat.{v} R) : Prop := AddGroup.FG M

theorem fgm_of_mono {M N : ModuleCat.{v} R} (f : M ⟶ N) [Mono f] (h : FGM N) : FGM M :=
  fg_of_injective f.hom.toAddMonoidHom ((ModuleCat.mono_iff_injective f).1 inferInstance) h

theorem fgm_of_epi {M N : ModuleCat.{v} R} (f : M ⟶ N) [Epi f] (h : FGM M) : FGM N :=
  fg_of_surjective f.hom.toAddMonoidHom ((ModuleCat.epi_iff_surjective f).1 inferInstance) h

theorem fgm_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N) (h : FGM M) : FGM N := fgm_of_epi e.hom h

theorem fgm_of_isZero {M : ModuleCat.{v} R} (h : IsZero M) : FGM M := by
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  exact fg_of_subsingleton

theorem fgm_iff_of_linearEquiv {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) : AddGroup.FG M ↔ AddGroup.FG N :=
  fg_iff_of_addEquiv e.toAddEquiv

variable (S : ShortComplex (ModuleCat.{v} R))

/-- **Extensions in `ModuleCat R`.** -/
theorem fg_X₂_of_exact (hS : S.Exact) (h₁ : FGM S.X₁) (h₃ : FGM S.X₃) : FGM S.X₂ := by
  rw [ShortComplex.moduleCat_exact_iff] at hS
  refine fg_of_exact S.f.hom.toAddMonoidHom S.g.hom.toAddMonoidHom (fun a => ?_) hS h₁ h₃
  change (S.f ≫ S.g).hom a = 0
  rw [S.zero]; rfl

/-- The homology of a short complex is a subquotient of its middle term. -/
theorem fg_homology_of_fg (h : FGM S.X₂) : FGM S.homology :=
  fgm_of_epi S.homologyπ (fgm_of_mono S.iCycles h)

end ModuleCat

section LES

variable {R : Type u} [Ring R] {S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℕ)}
  (hS : S.ShortExact)
include hS

/-- `H_n(X₂)` is finitely generated if `H_n(X₁)` and `H_n(X₃)` are. -/
theorem fg_homology_X₂ (n : ℕ) (h₁ : FGM (S.X₁.homology n)) (h₃ : FGM (S.X₃.homology n)) :
    FGM (S.X₂.homology n) :=
  fg_X₂_of_exact _ (hS.homology_exact₂ n) h₁ h₃

/-- `H_{n+1}(X₃)` is finitely generated if `H_{n+1}(X₂)` and `H_n(X₁)` are. -/
theorem fg_homology_X₃_succ (n : ℕ) (h₂ : FGM (S.X₂.homology (n + 1))) (h₁ : FGM (S.X₁.homology n)) :
    FGM (S.X₃.homology (n + 1)) :=
  fg_X₂_of_exact _ (hS.homology_exact₃ (n + 1) n rfl) h₂ h₁

/-- `H_0(X₃)` is a quotient of `H_0(X₂)`. -/
theorem fg_homology_X₃_zero (h₂ : FGM (S.X₂.homology 0)) : FGM (S.X₃.homology 0) := by
  have : Epi S.g := hS.epi_g
  have : Epi (S.g.f 0) := (hS.map_of_exact (HomologicalComplex.eval _ _ 0)).epi_g
  have : Epi (HomologicalComplex.homologyMap S.g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (fun j h => by
      change j + 1 = 0 at h; omega)
  exact fgm_of_epi (HomologicalComplex.homologyMap S.g 0) h₂

theorem fg_homology_X₃ (n : ℕ) (h₂ : FGM (S.X₂.homology n))
    (h₁ : ∀ m, m + 1 = n → FGM (S.X₁.homology m)) : FGM (S.X₃.homology n) := by
  cases n with
  | zero => exact fg_homology_X₃_zero hS h₂
  | succ m => exact fg_homology_X₃_succ hS m h₂ (h₁ m rfl)

end LES

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
