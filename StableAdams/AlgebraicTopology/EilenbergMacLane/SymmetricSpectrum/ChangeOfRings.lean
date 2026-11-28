module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.RingSpectrum
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.ChangeOfRings
public import StableAdams.CategoryTheory.Monoidal.Mod.Algebra.Map
public import StableAdams.RingTheory.Localization.Int.AtPrime
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped DayFunctor

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

def coefficientChangeNat : (coefficientSequence R).functor ⟶
    (coefficientSequence S).functor :=
  Functor.whiskerLeft SymmetricSequence.sphere.functor (simplicialCoefficientNat φ)

instance coefficientChangeNatMonoidal : (coefficientChangeNat φ).IsMonoidal := by
  change NatTrans.IsMonoidal
    (Functor.whiskerLeft SymmetricSequence.sphere.functor (simplicialCoefficientNat φ))
  infer_instance

def coefficientChangeDay : coefficientSequence R ⟶ coefficientSequence S :=
  ⟨coefficientChangeNat φ⟩

instance coefficientChangeDayIsMonHom : IsMonHom (coefficientChangeDay φ) := by
  have : NatTrans.IsMonoidal (coefficientChangeDay φ).natTrans :=
    coefficientChangeNatMonoidal φ
  exact DayFunctor.isMonHom (coefficientChangeDay φ)

theorem coefficientChangeDay_generator :
    sphereGenerator R ≫ coefficientChangeDay φ = sphereGenerator S := by
  apply DayFunctor.hom_ext
  apply NatTrans.ext
  funext k
  exact simplicialCoefficientNat_generator φ (SymmetricSequence.sphere.functor.obj k)

def coefficientSpectrumMap : coefficientSpectrum R ⟶ coefficientSpectrum S :=
  AlgebraUnder.map (R := SymmetricSequence.sphere)
    (A := coefficientSequence R) (B := coefficientSequence S)
    (f := sphereGenerator R) (f' := sphereGenerator S) (coefficientChangeDay φ) (coefficientChangeDay_generator φ)

instance coefficientSpectrumMapIsMonHom : IsMonHom (coefficientSpectrumMap φ) :=
  AlgebraUnder.mapIsMonHom (R := SymmetricSequence.sphere)
    (A := coefficientSequence R) (B := coefficientSequence S)
    (f := sphereGenerator R) (f' := sphereGenerator S) (coefficientChangeDay φ) (coefficientChangeDay_generator φ)

theorem coefficientSpectrumMap_hom :
    (coefficientSpectrumMap φ).hom = coefficientChangeDay φ := rfl

theorem coefficientSpectrumMap_simplex (k : FiniteBijection) (n : SimplexCategoryᵒᵖ)
    (a : StableAdams.ArithmeticFractureSquare.ReducedFree.Lmod R
      (pointedLevel (SymmetricSequence.sphere.functor.obj k) n)) :
    ((coefficientSpectrumMap φ).hom.natTrans.app k).right.app n a =
      coefficientMap φ (pointedLevel (SymmetricSequence.sphere.functor.obj k) n) a := rfl

variable (p : ℕ) [Fact p.Prime]

def residueHom : StableAdams.ArithmeticFractureSquare.PLocal.R p →+* ZMod p :=
  (StableAdams.ArithmeticFractureSquare.PLocal.residueEquiv p).toRingHom.comp
    (Ideal.Quotient.mk (Ideal.span {StableAdams.ArithmeticFractureSquare.PLocal.pR p}))

theorem residueHom_intCast (z : ℤ) :
    residueHom p (algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) z) = (z : ZMod p) :=
  StableAdams.ArithmeticFractureSquare.PLocal.residueEquiv_algebraMap p z

theorem residueHom_p : residueHom p (StableAdams.ArithmeticFractureSquare.PLocal.pR p) = 0 := by
  rw [StableAdams.ArithmeticFractureSquare.PLocal.pR, residueHom_intCast]
  simp

def coefficientQuotient :
    coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p) ⟶ coefficientSpectrum (ZMod p) :=
  coefficientSpectrumMap (residueHom p)

instance coefficientQuotientIsMonHom : IsMonHom (coefficientQuotient p) :=
  coefficientSpectrumMapIsMonHom (residueHom p)

end StableAdams.EilenbergMacLaneRingSpectrum
