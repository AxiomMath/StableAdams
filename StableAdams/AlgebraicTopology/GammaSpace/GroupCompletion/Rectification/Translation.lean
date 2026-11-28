module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.SimplicialMonoidBar
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.HomotopyCartesian
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section
open CategoryTheory Opposite Simplicial

namespace StableAdams.McDuffSegalGroupCompletion
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification RectifiedBar ActionBar IntegralBar

variable {C : UniverseGeneralFreeAlgebraMonad.FreeEU.Tmonad.{1}.Algebra}

/-- **Left translation in `sMon C` is weak** under `π₀`-inverses. -/
theorem weak_lTr_sMon (hC : GrouplikeOmegaSpectrum.RInv C) (c : (sMon C).obj (op ⦋0⦌)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lTr (𝟙 (sMon C)) c) :=
  GrouplikeOmegaSpectrum.rT_weak hC c

/-- **Right translation in `sMon C` is weak** under `π₀`-inverses. -/
theorem weak_rTr_sMon (hC : GrouplikeOmegaSpectrum.RInv C) (c : (sMon C).obj (op ⦋0⦌)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rTr c).g :=
  GrouplikeOmegaSpectrum.lT_weak hC c

/-- **Right translation by `f ℓ` is an integral quasi-isomorphism** when the target has `π₀`-inverses. -/
theorem quasiIso_rTrVia {M : SimplexCategoryᵒᵖ ⥤ MonCat.{1}} (f : M ⟶ sMon C) (hC : GrouplikeOmegaSpectrum.RInv C)
    (ℓ : M.obj (op ⦋0⦌)) : QuasiIso (SSet.chainComplexMap (rTrVia f ℓ).g liftedIntegerCoefficient) :=
  StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _
    (weak_rTr_sMon hC (f.app _ ℓ)) (ULift.{1} ℤ)


end StableAdams.McDuffSegalGroupCompletion
