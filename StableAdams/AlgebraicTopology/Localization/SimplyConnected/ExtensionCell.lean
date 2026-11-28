module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.ExtensionAdjunction
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.LocalityAndConnectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Disk-family extensions over a single generator cell

On a newly attached `B_j`, the extension of a disk family is a lifting problem for
`j □ (∂D^r₊ ↪ D^r₊)`; with `j = i_{s,n} □ ∂D^k₊`, associativity of the pushout-product and the
product disk-pair homeomorphism identify this with a member of `J` of disk dimension `k + r`;
locality of `Z` supplies the extension.

* `hasExtensions_J_box`: for `S`-local `Z`, every pointed map out of the source of
  `j □ (∂I^m ⊆ I^m)` extends along it, for every `j ∈ J` and `m ≥ 0`
  (`CompactTest.iterExtensionsEquiv` + the generator test).
* `familyExt_of_hasExtensions`: for a pointed `i : A → B` with `B` a `k`-space, extensions along
  `i □ (∂I^m ⊆ I^m)` give extensions of ordinary-product families: a map on `A × I^m`
  and a compatible map on `B × ∂I^m`, pointed on `{a₀} × I^m`, extend to `B × I^m`.
* `cell_family_ext`: the two combined for the cells `J S j`.
-/

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality

/-- A product of a `k`-space with a compact Hausdorff space (in `Type`) is a `k`-space for the
tests of universe `u`. -/
theorem isGeneratedBy_prod_compact {B : Type v} [TopologicalSpace B] [IsGeneratedBy tests.{u} B]
    (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] :
    IsGeneratedBy tests.{u} (B × T) :=
  have := isGeneratedBy_prod (X := B) (ULift.{u} T)
  ((Homeomorph.refl B).prodCongr (Homeomorph.ulift (X := T))).isQuotientMap.isGeneratedBy

/-- Cube boundaries are compact. -/
instance compactSpace_cubeBoundary' (m : ℕ) : CompactSpace (cubeBoundary m) :=
  isCompact_iff_compactSpace.mp (isClosed_cubeBoundary m).isCompact

section Generic

variable {A : Type v} {B : Type w} [TopologicalSpace A] [TopologicalSpace B]
  (a₀ : A) (b₀ : B) (i : C(A, B)) (hi : i a₀ = b₀) {Z : Type x} [TopologicalSpace Z] (z₀ : Z)
  (m : ℕ)

/-- **Families from pushout-product extensions.** If `(Z, z₀)` has the right lifting property
against `i □ (∂I^m ⊆ I^m)` and `B` is a `k`-space, then every continuous `H : A × I^m → Z`
sending `{a₀} × I^m` to `z₀`, together with a continuous `G : B × ∂I^m → Z` agreeing with it on
`A × ∂I^m` (along `i`), extends to a continuous `F : B × I^m → Z`. -/
theorem familyExt_of_hasExtensions [IsGeneratedBy tests.{u} B]
    (hext : SphereDegreeGen.HasExtensions (ppMap.{u} a₀ b₀ i hi (bdIncl m))
      (ppBase.{u} a₀ b₀ i hi (bdIncl m)) z₀)
    (G : C(B × cubeBoundary m, Z)) (H : C(A × Cube m, Z)) (hH : ∀ t, H (a₀, t) = z₀)
    (hGH : ∀ (a : A) (t : cubeBoundary m), H (a, t.1) = G (i a, t)) :
    ∃ F : C(B × Cube m, Z), (∀ a t, F (i a, t) = H (a, t)) ∧
      ∀ b (t : cubeBoundary m), F (b, t.1) = G (b, t) := by
  let G' : C(kProd.{u} B (cubeBoundary m), Z) :=
    G.comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  let H' : C(kProd.{u} A (Cube m), Z) :=
    H.comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  have hG' : ∀ t, G' (WithGeneratedByTopology.equiv.symm (b₀, t)) = z₀ := fun t => by
    change G (b₀, t) = z₀
    rw [← hi, ← hGH, hH]
  have hH' : ∀ t, H' (WithGeneratedByTopology.equiv.symm (a₀, t)) = z₀ := fun t => hH t
  let F₁ := smashDescPlus.{u} b₀ z₀ G' hG'
  let F₂ := smashDescPlus.{u} a₀ z₀ H' hH'
  have hcompat : ∀ w, F₁ (smashMap.{u} a₀ b₀ i hi (ContinuousMap.id _) w) =
      F₂ (smashMap.{u} a₀ a₀ (ContinuousMap.id A) (ContinuousMap.id_apply a₀) (bdIncl m) w) := by
    intro w
    induction w using Quot.ind with | mk p => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := WithGeneratedByTopology.equiv.symm.surjective p
    rcases t with t | t
    · exact (hGH a t).symm
    · rfl
  let φ : C(PP.{u} a₀ b₀ i hi (bdIncl m), Z) := ppDesc.{u} a₀ b₀ i hi (bdIncl m) F₁ F₂ hcompat
  obtain ⟨e, he⟩ := hext φ rfl
  have := isGeneratedBy_prod_compact.{u} (B := B) (Cube m)
  let ι : C(B × Cube m, kProd.{u} B (Plus (Cube m))) :=
    ⟨fun p => WithGeneratedByTopology.equiv.symm (p.1, Sum.inl p.2),
      continuous_symm_comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩
  refine ⟨e.comp ((smashMk.{u} b₀).comp ι), fun a t => ?_, fun b t => ?_⟩
  · exact DFunLike.congr_fun he (ppInr.{u} a₀ b₀ i hi (bdIncl m)
      (Quot.mk _ (WithGeneratedByTopology.equiv.symm (a, Sum.inl t))))
  · exact DFunLike.congr_fun he (ppInl.{u} a₀ b₀ i hi (bdIncl m)
      (Quot.mk _ (WithGeneratedByTopology.equiv.symm (b, Sum.inl t))))

end Generic

section Generators

variable (S : Submonoid ℤ) {Z : Type x} [TopologicalSpace Z] (z₀ : Z)

/-- **Pushout-products of generators with disk boundaries.** If `Z` is `S`-local in higher
degrees then it has the right lifting property against `j □ (∂I^m ⊆ I^m)` for every `j ∈ J` and
`m ≥ 0`: with `j = i_{s,n} □ ∂I^k`, associativity of the pushout-product and
`I^k × I^m ≅ I^{k+m}` (`CompactTest.iterExtensionsEquiv`) turn the problem into one along
`j_{s,n,k+m} ∈ J`. -/
theorem hasExtensions_J_box (hZ : IsSLocalHigh S z₀) (j : JIdx S) (m : ℕ) :
    SphereDegreeGen.HasExtensions
      (ppMap.{u} (JIdx.aBase.{u} j) (JIdx.bjBase.{u} j) (J.{u} S j) (JIdx.map_base.{u} j)
        (bdIncl m))
      (ppBase.{u} (JIdx.aBase.{u} j) (JIdx.bjBase.{u} j) (J.{u} S j) (JIdx.map_base.{u} j)
        (bdIncl m)) z₀ := by
  intro φ hφ
  have hgen := (SphereDegreeGen.generator_rlp_iff_isSLocalHigh.{u, x} S z₀).2 hZ
    ⟨j.s, j.n, j.two_le, j.k + m⟩
  let ψ : C(PPsum.{u} j.k m (sphereBase j.n) (bBase (j.s : ℤ) j.n) (SphereDegree.i (j.s : ℤ) j.n)
      (i_base (j.s : ℤ) j.n), Z) :=
    φ.comp ⟨(iterHomeomorph.{u} j.k m (sphereBase j.n) (bBase (j.s : ℤ) j.n)
      (SphereDegree.i (j.s : ℤ) j.n) (i_base (j.s : ℤ) j.n)).symm,
      (iterHomeomorph.{u} j.k m _ _ _ _).symm.continuous⟩
  have hψ : ψ (ppBase.{u} _ _ _ _ _) = z₀ := hφ
  obtain ⟨e, he⟩ := hgen ψ hψ
  have he0 : e (smashBase _) = z₀ :=
    SphereDegreeGen.extension_base (jMap_base.{u} (j.s : ℤ) j.n (j.k + m)) hψ he
  let E := (iterExtensionsEquiv.{u} j.k m (sphereBase j.n) (bBase (j.s : ℤ) j.n)
    (SphereDegree.i (j.s : ℤ) j.n) (i_base (j.s : ℤ) j.n) z₀ φ).symm ⟨⟨e, he0⟩, he⟩
  exact ⟨E.1.1, E.2⟩

/-- **Disk families over one generator cell.** If `Z` is `S`-local in higher degrees, then for
every `j ∈ J` and `m ≥ 0` a continuous `H : A_j × I^m → Z` sending `{*} × I^m` to `z₀` and a
continuous `G : B_j × ∂I^m → Z` agreeing with it along `j` on `A_j × ∂I^m` extend to a continuous
`F : B_j × I^m → Z`. -/
theorem cell_family_ext (hZ : IsSLocalHigh S z₀) (j : JIdx S) (m : ℕ)
    (G : C(JIdx.Bj.{u} j × cubeBoundary m, Z)) (H : C(JIdx.A.{u} j × Cube m, Z))
    (hH : ∀ t, H (JIdx.aBase.{u} j, t) = z₀)
    (hGH : ∀ (a : JIdx.A.{u} j) (t : cubeBoundary m), H (a, t.1) = G (J.{u} S j a, t)) :
    ∃ F : C(JIdx.Bj.{u} j × Cube m, Z), (∀ a t, F (J.{u} S j a, t) = H (a, t)) ∧
      ∀ b (t : cubeBoundary m), F (b, t.1) = G (b, t) :=
  familyExt_of_hasExtensions.{u} (JIdx.aBase.{u} j) (JIdx.bjBase.{u} j) (J.{u} S j)
    (JIdx.map_base.{u} j) z₀ m (hasExtensions_J_box.{u} S z₀ hZ j m) G H hH hGH

end Generators

end StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
