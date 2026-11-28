module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The long exact sequence of Moore homology

For a degreewise surjective map `f : G ⟶ H` of simplicial modules, the normalized Moore complexes
form a short exact sequence `0 → N(ker f) → N G → N H → 0` (`mooreSC_shortExact`): degreewise
surjectivity of `N f` comes from the Dold–Kan equivalence, exactness in the middle is elementwise.
Consequences of the long exact homology sequence: `homologyMap_bijective_of_vanish` (the kernel and
the source agree where the target vanishes in two consecutive degrees) and `δ_bijective_of_vanish`
(the connecting map is an isomorphism where the source vanishes).
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

/-! ### Exact sequences of chain complexes -/

section LES

variable {R : Type u} [Ring R] {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ)}
  (hS : S.ShortExact)
include hS

lemma ker_homologyMap_f (j : ℕ) :
    LinearMap.ker (HomologicalComplex.homologyMap S.f j).hom =
      LinearMap.range (hS.δ (j + 1) j rfl).hom :=
  ((hS.homology_exact₁ (j + 1) j rfl).moduleCat_range_eq_ker).symm

lemma ker_homologyMap_g (j : ℕ) :
    LinearMap.ker (HomologicalComplex.homologyMap S.g j).hom =
      LinearMap.range (HomologicalComplex.homologyMap S.f j).hom :=
  ((hS.homology_exact₂ j).moduleCat_range_eq_ker).symm

lemma ker_δ (j : ℕ) :
    LinearMap.ker (hS.δ (j + 1) j rfl).hom =
      LinearMap.range (HomologicalComplex.homologyMap S.g (j + 1)).hom :=
  ((hS.homology_exact₃ (j + 1) j rfl).moduleCat_range_eq_ker).symm

/-- Where the third term vanishes in degrees `j` and `j + 1`, `H_j(f)` is bijective. -/
theorem homologyMap_bijective_of_vanish (j : ℕ) (h1 : Subsingleton (S.X₃.homology (j + 1)))
    (h0 : Subsingleton (S.X₃.homology j)) :
    Function.Bijective (HomologicalComplex.homologyMap S.f j).hom := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, ker_homologyMap_f hS, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.range_eq_top, ← ker_homologyMap_g hS, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- Where the middle term vanishes in degrees `j` and `j + 1`, the connecting map is bijective. -/
theorem δ_bijective_of_vanish (j : ℕ) (h1 : Subsingleton (S.X₂.homology (j + 1)))
    (h0 : Subsingleton (S.X₂.homology j)) :
    Function.Bijective (hS.δ (j + 1) j rfl).hom := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, ker_δ hS, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.range_eq_top, ← ker_homologyMap_f hS, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x => Subsingleton.elim _ _

end LES

/-! ### The short exact sequence of Moore complexes -/

section Moore

variable {R : Type u} [CommRing R] {G H : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ H)

lemma kerι_comp : kerι f ≫ f = 0 := by
  ext n x
  exact x.2

/-- The short complex `N(ker f) → N G → N H`. -/
abbrev mooreSC : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk ((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f))
    ((normalizedMooreComplex (ModuleCat.{u} R)).map f)
    (by
      rw [← Functor.map_comp, kerι_comp]
      ext k x
      apply mooreIncl_injective H k
      rw [mooreIncl_naturality]
      simp only [HomologicalComplex.zero_f, NatTrans.app_zero, ModuleCat.hom_zero,
        LinearMap.zero_apply, map_zero])

variable {f}

/-- **`N` preserves degreewise surjections** (Dold–Kan). -/
theorem moore_surjective (hf : ∀ n, Function.Surjective (f.app n).hom) (k : ℕ) :
    Function.Surjective (((normalizedMooreComplex (ModuleCat.{u} R)).map f).f k).hom := by
  have : ∀ n, Epi (f.app n) := fun n => (ModuleCat.epi_iff_surjective _).2 (hf n)
  have : Epi f := NatTrans.epi_of_epi_app _
  have h1 : Epi ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).functor.map f) :=
    inferInstance
  have h2 : Epi (((normalizedMooreComplex (ModuleCat.{u} R)).map f).f k) :=
    (HomologicalComplex.eval _ _ k).map_epi
      ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).functor.map f)
  exact (ModuleCat.epi_iff_surjective _).1 h2

/-- **The short exact sequence of Moore complexes** of a degreewise surjection. -/
theorem mooreSC_shortExact (hf : ∀ n, Function.Surjective (f.app n).hom) :
    (mooreSC f).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => ?_
  refine
    { exact := ?_
      mono_f := (ModuleCat.mono_iff_injective _).2 ?_
      epi_g := (ModuleCat.epi_iff_surjective _).2 (moore_surjective hf k) }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (((normalizedMooreComplex (ModuleCat.{u} R)).map f).f k).hom x = 0 at hx
    have hx' : (f.app (op ⦋k⦌)).hom (mooreIncl G k x) = 0 := by
      rw [← mooreIncl_naturality, hx, map_zero]
    let y : (kerObj f) _⦋k⦌ := ⟨mooreIncl G k x, hx'⟩
    obtain ⟨z, hz⟩ : ∃ z, mooreIncl (kerObj f) k z = y := by
      rcases k with _ | k
      · exact mooreIncl_zero_surjective _ y
      · refine exists_incl _ k y fun i => Subtype.ext ?_
        exact mooreIncl_face G k x i
    refine ⟨z, mooreIncl_injective G k ?_⟩
    change mooreIncl G k ((((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f)).f k).hom z) = _
    rw [mooreIncl_naturality, hz]
    rfl
  · intro a b hab
    change (((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f)).f k).hom a =
      (((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f)).f k).hom b at hab
    have := congrArg (mooreIncl G k) hab
    rw [mooreIncl_naturality, mooreIncl_naturality] at this
    exact mooreIncl_injective _ k (Subtype.ext this)

end Moore

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
