module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.SmashComparison
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.RelativeHomologyIso
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient comparison is a homology isomorphism in every degree

* `epi_homologyMap_τ₂_zero` (generic): for a map of short exact sequences of `ℕ`-graded chain complexes which is epi on
  `H_0` of the outer terms, the middle term is epi on `H_0` (four lemma on the right-exact degree-`0` end of the long
  exact sequence);
* `isIso_homologyMap_τ₂` (generic): with homology isomorphisms on the outer terms, the middle term is a homology
  isomorphism in every degree, `quasiIso_τ₂`;
* **`isIso_homologyMap_qfSmash`**, **`isIso_homologyMap_qfSphere`**:
  the actual quotient comparisons `qfSmash : QF ⟶ Sing Y` and `qfSphere : QF ⟶ Sing CS (Fin N)` induce
  isomorphisms on homology in every degree, with any coefficients in an abelian category with coproducts.
-/

open CategoryTheory Limits Opposite Topology OnePoint Simplicial StableAdams.ConnectiveComplexKTheory ComposableArrows ZeroObject

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe v u

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₁ S₂ : ShortComplex (ChainComplex C ℕ)} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

include hS₁ in
theorem exact_homology_zero_end :
    (mk₃ (HomologicalComplex.homologyMap S₁.f 0) (HomologicalComplex.homologyMap S₁.g 0)
      (0 : S₁.X₃.homology 0 ⟶ 0)).Exact := by
  rw [exact_iff_δ₀]
  refine ⟨(hS₁.homology_exact₂ 0).exact_toComposableArrows, ?_⟩
  have : Epi S₁.g := hS₁.epi_g
  have he : Epi (HomologicalComplex.homologyMap S₁.g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S₁.g 0 (by simp)
  exact ((ShortComplex.mk (HomologicalComplex.homologyMap S₁.g 0) (0 : S₁.X₃.homology 0 ⟶ 0) (by simp)).exact_iff_epi
    rfl).2 he |>.exact_toComposableArrows

include hS₁ hS₂ in
/-- The middle term is epi on `H_0`. -/
theorem epi_homologyMap_τ₂_zero (h₁ : Epi (HomologicalComplex.homologyMap φ.τ₁ 0))
    (h₃ : Epi (HomologicalComplex.homologyMap φ.τ₃ 0)) : Epi (HomologicalComplex.homologyMap φ.τ₂ 0) := by
  let ψ := homMk₃ (f := mk₃ (HomologicalComplex.homologyMap S₁.f 0) (HomologicalComplex.homologyMap S₁.g 0)
      (0 : S₁.X₃.homology 0 ⟶ 0))
    (g := mk₃ (HomologicalComplex.homologyMap S₂.f 0) (HomologicalComplex.homologyMap S₂.g 0)
      (0 : S₂.X₃.homology 0 ⟶ 0))
    (HomologicalComplex.homologyMap φ.τ₁ 0) (HomologicalComplex.homologyMap φ.τ₂ 0)
    (HomologicalComplex.homologyMap φ.τ₃ 0) (𝟙 (0 : C))
    (by
      dsimp
      simp only [← HomologicalComplex.homologyMap_comp, φ.comm₁₂])
    (by
      dsimp [Precomp.map]
      simp only [← HomologicalComplex.homologyMap_comp, φ.comm₂₃])
    (by dsimp [Precomp.map]; simp)
  exact Abelian.epi_of_epi_of_epi_of_mono ψ (exact_homology_zero_end hS₁) (exact_homology_zero_end hS₂) h₁ h₃
    (by change Mono (𝟙 _); infer_instance)

include hS₁ hS₂ in
/-- **The middle term is a homology isomorphism in every degree.** -/
theorem isIso_homologyMap_τ₂ (h₁ : ∀ k, IsIso (HomologicalComplex.homologyMap φ.τ₁ k))
    (h₃ : ∀ k, IsIso (HomologicalComplex.homologyMap φ.τ₃ k)) (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ.τ₂ j) := by
  cases j with
  | zero =>
    have := mono_homologyMap_τ₂ φ hS₁ hS₂ 0 h₁ h₃
    have := epi_homologyMap_τ₂_zero φ hS₁ hS₂ (by have := h₁ 0; infer_instance) (by have := h₃ 0; infer_instance)
    exact isIso_of_mono_of_epi _
  | succ j => exact isIso_homologyMap_τ₂_succ φ hS₁ hS₂ j h₁ h₃

end Generic

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- **`qfSmash` is a homology isomorphism in every degree.** -/
theorem isIso_homologyMap_qfSmash [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (SSet.homologyMap (qfSmash I A) R k) := by
  have := isIso_homologyMap_τ₂ (SSetPair.chainComplexShortComplexMap (qfRel I A) R)
    ((qfPair I A).shortExact_chainComplexShortComplex R) ((inftySPair I A).shortExact_chainComplexShortComplex R)
    (by rw [SSetPair.chainComplexShortComplexMap_τ₁]; exact isIso_homologyMap_qfRel_left I A R)
    (by rw [SSetPair.chainComplexShortComplexMap_τ₃]; exact isIso_homologyMap_qfRel_rel I A R) k
  rw [SSetPair.chainComplexShortComplexMap_τ₂] at this
  exact this

/-- **`qfSphere : QF ⟶ Sing 𝕊^{2N}` is a homology isomorphism in every degree.** -/
theorem isIso_homologyMap_qfSphere [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (SSet.homologyMap (qfSphere I A) R k) := by
  have h1 := isIso_homologyMap_qfSmash I A R k
  have h2 : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (⟨smashSphereHomeo fun t : PosIdx I A => I t.1,
      (smashSphereHomeo _).continuous⟩ : C(SmashY I A, CS (Fin (smashN I A)))))) R k) := by
    let e := smashSphereHomeo fun t : PosIdx I A => I t.1
    refine isIso_homologyMap_of_homotopy R _ (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩) ?_ ?_ k
    · refine (ContinuousMap.Homotopy.refl (ContinuousMap.id (SmashY I A))).cast ?_ rfl
      ext y
      exact (e.symm_apply_apply y).symm
    · refine (ContinuousMap.Homotopy.refl (ContinuousMap.id (CS (Fin (smashN I A))))).cast ?_ rfl
      ext y
      exact (e.apply_symm_apply y).symm
  rw [qfSphere, SSet.homologyMap_comp]
  infer_instance

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
