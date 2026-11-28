module

public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.FiniteUnion
public import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.SimplicialScheme
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.OpenRestriction
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.CompactOpen
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Set
open StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.AnalyticFiniteHomology

variable (Z : Over SpecC)

def ptIn_preimage_homeomorph (U V : Z.left.Opens) (hUV : U ≤ V) :
    ptIn (opOver Z V) (V.ι ⁻¹ᵁ U) ≃ₜ ptIn Z U :=
  ((inclHomeo Z V).subtype (p := fun x ↦ x ∈ ptIn (opOver Z V) (V.ι ⁻¹ᵁ U))
    (q := fun x ↦ x.1 ∈ ptIn Z U) (fun _ ↦ Iff.rfl)).trans
    (subsetPreimageHomeomorph (ptIn Z U) (ptIn Z V) (fun _ hx ↦ hUV hx))

variable (p : ℕ) [Fact p.Prime]

lemma finiteHomology_ptIn_of_le_affine (h : AffinePointHomology p)
    [LocallyOfFiniteType Z.hom] (U V : Z.left.Opens)
    (hV : IsAffineOpen V) (hUV : U ≤ V) :
    HasFiniteHomology (ZMod p) (TopCat.of (ptIn Z U)) := by
  have : IsAffine (opOver Z V).left := hV
  have : IsLocallyNoetherian (opOver Z V).left :=
    LocallyOfFiniteType.isLocallyNoetherian (opOver Z V).hom
  have : IsNoetherian (opOver Z V).left := ⟨⟩
  have hfinite := finiteHomology_ptIn_of_affine_ambient (opOver Z V) p h
    (V.ι ⁻¹ᵁ U) (TopologicalSpace.NoetherianSpace.isCompact _)
  exact finiteHomology_of_homeomorph (ZMod p) (ptIn_preimage_homeomorph Z U V hUV).symm
    hfinite

theorem finiteTypePointHomology_of_affine (h : AffinePointHomology p) :
    FiniteTypePointHomology p := by
  classical
  intro Z hL hC
  have : LocallyOfFiniteType Z.hom := hL
  have : CompactSpace Z.left := hC
  obtain ⟨s, hs, heq⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (X := Z.left) (U := ⊤)).mp
      isCompact_univ
  have hfinite := finiteHomology_finiteUnion (ZMod p) hs.toFinset
    (fun i : Z.left.affineOpens ↦ ptIn Z i.1)
    (fun i _ ↦ isOpen_ptIn Z i.1) (fun t _ ht ↦ ?_)
  · have hcover : (⋃ i ∈ hs.toFinset, ptIn Z (i : Z.left.Opens)) = Set.univ := by
      have hcover' := congrArg (ptIn Z) heq
      ext x
      have := congrArg (fun S ↦ x ∈ S) hcover'
      simpa [ptIn] using this.symm
    rw [hcover] at hfinite
    exact finiteHomology_of_homeomorph (ZMod p) (Homeomorph.Set.univ _).symm hfinite
  · obtain ⟨i, hi⟩ := ht
    rw [← ptIn_iInf_finset]
    exact finiteHomology_ptIn_of_le_affine Z p h (⨅ j ∈ t, (j : Z.left.Opens)) i.1 i.2
      (iInf_le_of_le i (iInf_le _ hi))

end StableAdams.AnalyticFiniteHomology
