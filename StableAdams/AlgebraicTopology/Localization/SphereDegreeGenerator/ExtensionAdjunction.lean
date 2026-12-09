module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Extensions along `j_{s,n,k}` are disk-boundary lifts of `i_{s,n}^*`

By
mapping-space adjunction, lifting all `j_{s,n,k}` says that
`Map_*(B_{s,n}, Z) → Map_*(S^n, Z)` lifts every disk boundary.

* `HasExtensions f p₀ z₀`: the right lifting property of the pointed space `(Z, z₀)` (i.e. of
  `Z → *`) against a pointed map `f : (P, p₀) → Q`: every pointed `a : P → Z` extends along `f`.
* `hasExtensions_jMap_iff`: `Z` has the RLP against `j_{s,n,k}` iff
  `i_{s,n}^* : Map_*(B_{s,n}, Z) → Map_*(S^n, Z)` has the RLP against `∂I^k ⊆ I^k`
  (through `CompactTest.extensionsEquivLifts`).
-/

open Topology Set StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-- **Right lifting property of a pointed space against a pointed map.** `(Z, z₀)` (that is, the
map `Z → *`) has the right lifting property against `f : (P, p₀) → Q`: every pointed map
`a : P → Z` extends along `f`. (When `f` is pointed, any extension is automatically pointed.) -/
def HasExtensions {P : Type v} {Q : Type w} [TopologicalSpace P] [TopologicalSpace Q]
    (f : C(P, Q)) (p₀ : P) {Z : Type x} [TopologicalSpace Z] (z₀ : Z) : Prop :=
  ∀ a : C(P, Z), a p₀ = z₀ → ∃ e : C(Q, Z), e.comp f = a

/-- An extension of a pointed map along a pointed map is pointed. -/
theorem extension_base {P : Type v} {Q : Type w} [TopologicalSpace P] [TopologicalSpace Q]
    {f : C(P, Q)} {p₀ : P} {q₀ : Q} (hf : f p₀ = q₀) {Z : Type x} [TopologicalSpace Z] {z₀ : Z}
    {a : C(P, Z)} (ha : a p₀ = z₀) {e : C(Q, Z)} (he : e.comp f = a) : e q₀ = z₀ := by
  rw [← hf, ← ContinuousMap.comp_apply, he, ha]

/-- Cubes are `k`-spaces (compact Hausdorff). -/
instance isGeneratedBy_cube (k : ℕ) : IsGeneratedBy tests.{u} (Cube k) :=
  isGeneratedBy_tests_of_compact.{u} (Cube k)

instance compactSpace_cubeBoundary (k : ℕ) : CompactSpace (cubeBoundary k) :=
  isCompact_iff_compactSpace.mp (isClosed_cubeBoundary k).isCompact

/-- Cube boundaries are `k`-spaces (compact Hausdorff). -/
instance isGeneratedBy_cubeBoundary (k : ℕ) : IsGeneratedBy tests.{u} (cubeBoundary k) :=
  isGeneratedBy_tests_of_compact.{u} (cubeBoundary k)

section Generators

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ) {Z : Type x} [TopologicalSpace Z] (z₀ : Z)

/-- The pointed map out of `B ∧ ∂I^k₊` adjoint to `g : ∂I^k → Map_*(B, Z)`, and the one out of
`S^n ∧ I^k₊` adjoint to `h : I^k → Map_*(S^n, Z)`, are compatible when `i^* ∘ g = h ∘ j`. -/
theorem compat_of_square (g : C(cubeBoundary k, MapStar.{u} (SphereDegree.bBase s n) z₀))
    (h : C(Cube k, MapStar.{u} (sphereBase n) z₀))
    (hgh : ∀ t : cubeBoundary k, h t =
      precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀ (g t))
    (w : Smash.{u} (T := cubeBoundary k) (sphereBase n)) :
    ((smashPointedExpEquiv (SphereDegree.bBase s n) z₀).symm g).1
        (smashMap.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
          (SphereDegree.i_base s n) (ContinuousMap.id _) w) =
      ((smashPointedExpEquiv (sphereBase n) z₀).symm h).1
        (smashMap.{u} (sphereBase n) (sphereBase n) (ContinuousMap.id _) (ContinuousMap.id_apply _)
          (bdIncl k) w) := by
  set F₁ := (smashPointedExpEquiv (SphereDegree.bBase s n) z₀).symm g
  set F₂ := (smashPointedExpEquiv (sphereBase n) z₀).symm h
  have h1 := smashPointedExpEquiv_comp_source (sphereBase n) (SphereDegree.bBase s n)
    (SphereDegree.i s n) (SphereDegree.i_base s n) z₀ F₁
  have h2 := smashPointedExpEquiv_comp_param (sphereBase n) (bdIncl k) z₀ F₂
  have hmid : (precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀).comp
      (smashPointedExpEquiv (SphereDegree.bBase s n) z₀ F₁) =
      (smashPointedExpEquiv (sphereBase n) z₀ F₂).comp (bdIncl k) := by
    simp only [F₁, F₂, Equiv.apply_symm_apply]
    ext t : 1
    exact (hgh t).symm
  have key := h1.trans (hmid.trans h2.symm)
  have := congrArg Subtype.val ((smashPointedExpEquiv (sphereBase n) z₀).injective key)
  exact DFunLike.congr_fun this w

/-- **Mapping-space adjunction for the generators.** `(Z, z₀)` has the right lifting property
against `j_{s,n,k} = i_{s,n} □ (∂I^k₊ ↪ I^k₊)` iff restriction
`i_{s,n}^* : Map_*(B_{s,n}, Z) → Map_*(S^n, Z)` has the right lifting property against
`∂I^k ⊆ I^k`. -/
theorem hasExtensions_jMap_iff :
    HasExtensions (SphereDegree.jMap.{u} s n k) (SphereDegree.jSourceBase.{u} s n k) z₀ ↔
      HasRLPSet (cubeBoundary k)
        (precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀) := by
  constructor
  · intro hext g h hgh
    let F₁ := (smashPointedExpEquiv (SphereDegree.bBase s n) z₀).symm g
    let F₂ := (smashPointedExpEquiv (sphereBase n) z₀).symm h
    let φ : C(SphereDegree.jSource.{u} s n k, Z) :=
      ppDesc.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
        (SphereDegree.i_base s n) (bdIncl k) F₁.1 F₂.1 (compat_of_square s n k z₀ g h hgh)
    have hφ : φ (SphereDegree.jSourceBase.{u} s n k) = z₀ := F₁.2
    obtain ⟨e, he⟩ := hext φ hφ
    have he0 : e (SphereDegree.jTargetBase.{u} s n k) = z₀ :=
      extension_base (SphereDegree.jMap_base.{u} s n k) hφ he
    let ℓ := extensionsEquivLifts.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
      (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ ⟨⟨e, he0⟩, he⟩
    have htop : adjTop.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
        (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ = g := by
      exact (smashPointedExpEquiv _ z₀).apply_symm_apply g
    have hbot : adjBot.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
        (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ = h := by
      exact (smashPointedExpEquiv _ z₀).apply_symm_apply h
    refine ⟨ℓ.1, fun t => ?_, ?_⟩
    · have := DFunLike.congr_fun (ℓ.2.1.trans htop) t
      exact this
    · exact ℓ.2.2.trans hbot
  · intro hrlp φ hφ
    set g := adjTop.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
      (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ
    set h := adjBot.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
      (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ
    have hsq := adjSquare_comm.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
      (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ
    obtain ⟨l, hl, hpl⟩ := hrlp g h fun t => (DFunLike.congr_fun hsq t).symm
    let L : Lifts.{u} (sphereBase n) (SphereDegree.bBase s n) (SphereDegree.i s n)
        (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ :=
      ⟨l, ContinuousMap.ext hl, hpl⟩
    let E := (extensionsEquivLifts.{u} (sphereBase n) (SphereDegree.bBase s n)
      (SphereDegree.i s n) (SphereDegree.i_base s n) (bdIncl k) z₀ φ hφ).symm L
    exact ⟨E.1.1, E.2⟩

end Generators

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
