module

public import Mathlib.RingTheory.Noetherian.Defs
public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarRealization
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarHomology
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.GroupHomology
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homogeneous bar model `K(A, 1)` has finitely generated homology

For a finitely generated abelian group `A : Type u` and a commutative Noetherian ring `Λ` with
finitely generated additive group (e.g. `ULift.{u} ℤ`), every `singH Λ (K A) n` of the actual
homogeneous bar model `StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A` is finitely generated (`fg_singH_K`).

Route: `singH ≃ mathlibH` (`SerreSS.abutmentEquiv`), `mathlibH (K A) ≅ H_n(HC Λ A)`
(`HomogeneousBarChains.singHomIso`), `HC Λ A ≅ C_•(Multiplicative A; Λ)` (`inhomIso`, Mathlib's
inhomogeneous chains of the trivial representation), and `fg_groupHomology_trivial`.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

theorem fg_singH_K (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Fact (AddGroup.FG Λ)]
    (A : Type u) [AddCommGroup A] [hA : AddGroup.FG A] (n : ℕ) :
    AddGroup.FG (SerreSS.singH Λ (HomogeneousBar.K A) n) := by
  classical
  have : Group.FG (Multiplicative A) := AddGroup.fg_iff_mul_fg.1 hA
  have h := fg_groupHomology_trivial (k := Λ) (G := Multiplicative A) n
  have h1 : FGM ((HomogeneousBarChains.HC Λ A).homology n) :=
    fgm_of_iso (HomologicalComplex.homologyMapIso (HomogeneousBarChains.inhomIso Λ A) n).symm h
  rw [fg_singH_iff_mathlibH]
  exact fgm_of_iso (HomogeneousBarChains.singHomIso Λ A n) h1

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
