module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import StableAdams.CategoryTheory.Monoidal.DayConvolution.Monoid
public import StableAdams.Topology.Category.CGWH.Pointed.Circle
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SymmetricSequence
public import StableAdams.Topology.Category.CGWH.Pointed.SmashPower
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.Category.CGWH.Pointed.Colimits
import StableAdams.Topology.Category.CGWH.Pointed.Limits

@[expose] public section

/-!
# The native sphere and symmetric spectra of pointed CGWH spaces

* `sphereT := DayFunctor.mk (smashPowFunctor circle)`: the sphere symmetric sequence
  `𝕊_t(n) = C_t^{∧n}` of the native circle `C_t = I/∂I`, with coordinate permutations; it is a
  commutative monoid for Day convolution (`DayFunctor.monObj`, `DayFunctor.isCommMonObj`) whose
  multiplication restricted along the Day unit is ordered concatenation.
* `TopSymSpectrum := Mod TopSymSeq sphereT`: symmetric spectra of pointed CGWH spaces.
* The generic module calculus (`StableAdams.SectionedFibrationClassification.SymSp.RelSmash`, `ModHom`), proved for any symmetric
  monoidal category with coequalizers preserved by `X ⊗ -` and (for closedness) equalizers and
  closedness, applies verbatim: relative smash `E ∧_𝕊 D = coeq(E ⊙ 𝕊 ⊙ D ⇉ E ⊙ D)` is a symmetric
  monoidal structure with unit `𝕊`, closed with internal hom the mapping equalizer.
-/

universe u

open CategoryTheory MonoidalCategory Limits MonObj

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra PtCGWH
open scoped DayFunctor

/-- **The native sphere** `𝕊_t(n) = C_t^{∧n}`. -/
noncomputable abbrev sphereT : TopSymSeq.{u} := DayFunctor.mk (smashPowFunctor PtCGWH.circle.{u})

instance sphereT_isCommMonObj : IsCommMonObj sphereT.{u} := inferInstance

/-- **Symmetric spectra of pointed CGWH spaces**: modules over the native sphere. -/
abbrev TopSymSpectrum := Mod TopSymSeq.{u} sphereT.{u}

/-- Limits in symmetric sequences (pointwise). -/
instance seq_hasLimitsOfSize : HasLimitsOfSize.{0, 0} TopSymSeq.{u} :=
  Adjunction.has_limits_of_equivalence (DayFunctor.equiv FiniteBijection PtCGWH.{u}).functor

instance seq_hasColimitsOfSize : HasColimitsOfSize.{0, 0} TopSymSeq.{u} :=
  Adjunction.has_colimits_of_equivalence (DayFunctor.equiv FiniteBijection PtCGWH.{u}).functor

/-- The sphere's Day multiplication restricted along the Day unit is the smash-power
multiplication (ordered concatenation). -/
theorem sphere_mul_restrict (k l : FiniteBijection) :
    (DayFunctor.η sphereT.{u} sphereT.{u}).app (k, l) ≫
        (MonObj.mul : sphereT.{u} ⊗ sphereT.{u} ⟶ sphereT.{u}).natTrans.app (k ⊗ l) =
      Functor.LaxMonoidal.μ (smashPowFunctor PtCGWH.circle.{u}) k l :=
  DayFunctor.η_app_comp_mul_natTrans_app (F := sphereT.{u}) k l

end StableAdams.SectionedFibrationClassification.TopSp
