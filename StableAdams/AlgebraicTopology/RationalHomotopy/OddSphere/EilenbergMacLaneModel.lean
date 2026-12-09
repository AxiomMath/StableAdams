module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import StableAdams.Topology.Sphere.CubeQuotient.FoldingMap
public import StableAdams.Topology.CWComplex.HomotopyType.WhiskerVertexModel
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.InfiniteCyclic
import StableAdams.AlgebraicTopology.Postnikov.ObstructionFreeExtension
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false

open CategoryTheory Topology
open TauCeti
open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.SphereKTheory.DiagonalSupport
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.EM

abbrev SpherePostnikovSection (n : ℕ) : TopCat :=
  killHomotopyGroups (n + 1) (TopCat.of (Sphere n)) (sphereBasepoint n)

namespace SpherePostnikovSection

abbrev incl (n : ℕ) : C(Sphere n, SpherePostnikovSection n) :=
  (killHomotopyGroupsIncl (n + 1) (TopCat.of (Sphere n)) (sphereBasepoint n)).hom

theorem sphere_pathConnected (n : ℕ) (hn : 1 ≤ n) : PathConnectedSpace (Sphere n) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  refine isPathConnected_sphere ?_ 0 zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_cast
  omega

theorem pathConnectedSpace (n : ℕ) (hn : 1 ≤ n) : PathConnectedSpace (SpherePostnikovSection n) := by
  have := sphere_pathConnected n hn
  exact instPathConnectedSpaceKillHomotopyGroups (n + 1) (TopCat.of (Sphere n))
    (sphereBasepoint n)

theorem piMap_incl_bijective (n k : ℕ) (hk : k ≤ n) (x : Sphere n) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) (incl n) (rfl : incl n x = incl n x)) :=
  (killHomotopyGroupsRelativeCWComplex (n + 1) (TopCat.of (Sphere n))
    (sphereBasepoint n)).bijective_homotopyGroupMap
    (fun _ hm => isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι
      (n + 1) (TopCat.of (Sphere n)) (sphereBasepoint n) hm)
    (by simpa using Nat.lt_succ_of_le hk) x

theorem subsingleton_pi_ne (n k : ℕ) (hn : 1 ≤ n) (hk : k ≠ n)
    (z : SpherePostnikovSection n) : Subsingleton (HomotopyGroup.Pi k (SpherePostnikovSection n) z) := by
  have := pathConnectedSpace n hn
  refine StableAdams.ArithmeticFractureSquare.PostnikovSkeleton.subsingleton_homotopyGroup_of_pathConnected
    (y₀ := incl n (sphereBasepoint n)) ?_ z
  rcases lt_or_gt_of_ne hk with h | h
  · have : Subsingleton (HomotopyGroup.Pi k (Sphere n) (sphereBasepoint n)) :=
      subsingleton_homotopyGroup_sphere_of_lt (n := n)
        (by simp) (by simpa using h) _
    exact (piMap_incl_bijective n k (Nat.le_of_lt h) (sphereBasepoint n)).2.subsingleton
  · exact subsingleton_homotopyGroup_killHomotopyGroups (n + 1)
      (TopCat.of (Sphere n)) (sphereBasepoint n) (by omega)

theorem pi_sphere_mulEquiv {n : ℕ} [NeZero n] (x : Sphere n) :
    Nonempty (HomotopyGroup.Pi n (Sphere n) x ≃* Multiplicative ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  exact StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.pin_sphere_n_mulEquiv_int k x

theorem isKZ (n : ℕ) [NeZero n] : EM.IsKZ n (SpherePostnikovSection n) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have := pathConnectedSpace n hn
  obtain ⟨e⟩ := pi_sphere_mulEquiv (sphereBasepoint n)
  let f := MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin n) (incl n) rfl)
    (piMap_incl_bijective n n le_rfl (sphereBasepoint n))
  exact IsKZ.of_mulEquiv (fun k _ hk z => subsingleton_pi_ne n k hn hk z)
    (incl n (sphereBasepoint n)) (f.symm.trans e)

theorem simplyConnectedSpace (n : ℕ) (hn : 2 ≤ n) :
    SimplyConnectedSpace (SpherePostnikovSection n) := by
  have := pathConnectedSpace n (by omega)
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1
    (fun x => subsingleton_pi_ne n 1 (by omega) (by omega) x)

instance sphereCW (n : ℕ) :
    CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  sphereCWComplex (Fintype.card_fin (n + 1))

instance sphereWholeCW (n : ℕ) : CWComplex (Set.univ : Set (Sphere n)) :=
  StableAdams.ArithmeticFractureSquare.CWHEP.Whisker.subtypeCW _

theorem sphere_no_high_cells (n m : ℕ) (hm : n + 1 < m) :
    IsEmpty (RelCWComplex.cell (Set.univ : Set (Sphere n)) m) :=
  isEmpty_cell_sphereCWComplex (Fintype.card_fin (n + 1)) (by omega)

instance modelCW (n : ℕ) : CWComplex (Set.univ : Set (SpherePostnikovSection n)) :=
  killHomotopyGroupsCWComplex (n + 1) (TopCat.of (Sphere n)) (sphereBasepoint n)
    (sphere_no_high_cells n)

theorem isClosedHEP_base (n : ℕ) (z : SpherePostnikovSection n) :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({z} : Set (SpherePostnikovSection n)) :=
  StableAdams.ArithmeticFractureSquare.CWCat.isClosedHEP_singleton_univ z

theorem hasPointedCWType (n : ℕ) (z : SpherePostnikovSection n) :
    StableAdams.ArithmeticFractureSquare.Telescope.HasPointedCWType (SpherePostnikovSection n) z :=
  StableAdams.ArithmeticFractureSquare.CWCat.hasPointedCWType_of_cw (modelCW n) z

theorem exists_extend {n : ℕ} {Z : Type} [TopologicalSpace Z]
    (f : C(Sphere n, Z))
    (hZ : ∀ k, n < k → Subsingleton (HomotopyGroup.Pi k Z (f (sphereBasepoint n)))) :
    ∃ F : C(SpherePostnikovSection n, Z), F.comp (incl n) = f := by
  obtain ⟨F, hF⟩ := (TopCat.ofHom f).exists_killHomotopyGroupsIncl_comp_eq
    (n := n + 1) (x := sphereBasepoint n) (fun k hk => hZ k (by omega))
  exact ⟨F.hom, congrArg TopCat.Hom.hom hF⟩

end SpherePostnikovSection
end StableAdams.OddSphereHomotopyType.Rational.EM
