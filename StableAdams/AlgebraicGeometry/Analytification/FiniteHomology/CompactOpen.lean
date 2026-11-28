module

public import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.SimplicialScheme
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.OpenRestriction
public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.FiniteUnion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Set
open StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.AnalyticFiniteHomology

variable (Z : Over SpecC)

lemma isOpen_ptIn (U : Z.left.Opens) : IsOpen (ptIn Z U) := by
  change IsOpen {x : Pt Z.hom | x.1 default ∈ U}
  rw [← (isOpenEmbedding_incl Z.hom U).2]
  exact (isOpenEmbedding_incl Z.hom U).1.isOpen_range

lemma ptIn_iInf_finset {ι : Type*} (t : Finset ι) (U : ι → Z.left.Opens) :
    ptIn Z (⨅ i ∈ t, U i) = ⋂ i ∈ t, ptIn Z (U i) := by
  have heq : ((⨅ i ∈ t, U i : Z.left.Opens) : Set Z.left) =
      ⋂ i ∈ t, (U i : Set Z.left) := by
    rw [← Finset.inf_eq_iInf, TopologicalSpace.Opens.coe_finset_inf, Finset.inf_eq_iInf]
    rfl
  ext x
  change x.1 default ∈ ((⨅ i ∈ t, U i : Z.left.Opens) : Set Z.left) ↔ _
  rw [heq]
  simp [ptIn]

variable (p : ℕ) [Fact p.Prime]

lemma finiteHomology_ptIn_affine (h : AffinePointHomology p)
    [LocallyOfFiniteType Z.hom] {U : Z.left.Opens} (hU : IsAffineOpen U) :
    HasFiniteHomology (ZMod p) (TopCat.of (ptIn Z U)) := by
  have : IsAffine (opOver Z U).left := hU
  exact finiteHomology_of_homeomorph (ZMod p) (inclHomeo Z U).symm
    (h (opOver Z U) inferInstance inferInstance)

lemma finiteHomology_ptIn_of_affine_ambient (h : AffinePointHomology p)
    [LocallyOfFiniteType Z.hom] [IsAffine Z.left]
    (U : Z.left.Opens) (hU : IsCompact (U : Set Z.left)) :
    HasFiniteHomology (ZMod p) (TopCat.of (ptIn Z U)) := by
  classical
  obtain ⟨s, hs, rfl⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  have hfinite := finiteHomology_finiteUnion (ZMod p) hs.toFinset
    (fun i : Z.left.affineOpens ↦ ptIn Z i.1)
    (fun i _ ↦ isOpen_ptIn Z i.1) (fun t _ ht ↦ ?_)
  · have heq : ptIn Z (⨆ i ∈ s, (i : Z.left.Opens)) =
        ⋃ i ∈ hs.toFinset, ptIn Z (i : Z.left.Opens) := by
      ext x
      simp [ptIn]
    rw [heq]
    exact hfinite
  · have : Nonempty {i // i ∈ t} := ht.to_subtype
    have ha : IsAffineOpen (⨅ i ∈ t, (i : Z.left.Opens)) := by
      simpa only [iInf_subtype] using
        (IsAffineOpen.iInf (fun i : {i // i ∈ t} ↦ i.1.2))
    rw [← ptIn_iInf_finset]
    exact finiteHomology_ptIn_affine Z p h ha

end StableAdams.AnalyticFiniteHomology
