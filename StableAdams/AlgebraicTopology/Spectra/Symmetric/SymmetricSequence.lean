/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import StableAdams.CategoryTheory.FiniteBijection.Basic
public import Mathlib.CategoryTheory.Monoidal.DayConvolution.DayFunctor
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.WithTerminal.Cone
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Closed

@[expose] public section

/-! Adapted from Tau Ceti (Apache 2.0) at da4d8dc48847cea93910477b85cf0cd427f169b3,
`TauCeti/AlgebraicTopology/Spectra/SymmetricSequence.lean`. -/

/-!
# Symmetric sequences of pointed simplicial sets

A symmetric sequence of pointed simplicial sets is a functor `X` from the finite-bijection
groupoid to pointed simplicial sets: a sequence of pointed simplicial sets `X_n`, the value at
the standard finite set `Fin n`, with a based action of the symmetric group `Σ_n` on each.

Symmetric sequences carry the Day convolution product along the block sum of finite sets. Its
`n`-th level is the left Kan extension
`(X ⊗ Y)_n = colim_{Fin p ⊕ Fin q ≃ Fin n} X_p ∧ Y_q`,
which Hovey, Shipley and Smith write as the wedge `⋁_{p+q=n} (Σ_n)₊ ∧_{Σ_p × Σ_q} (X_p ∧ Y_q)`
of induced representations; that identification is not formalized here. We define
`SymmetricSequence` as Mathlib's type synonym `FiniteBijection ⊛⥤ PointedSSet` carrying the Day
convolution monoidal structure, and check that the hypotheses of Mathlib's construction hold:

* pointed simplicial sets have all small colimits, as an undercategory of simplicial sets, so
  the Day convolution and its unit exist as pointwise left Kan extensions;
* the smash product of pointed simplicial sets is closed and symmetric, so smashing with a fixed
  pointed simplicial set on either side preserves colimits.

As the block sum on finite sets and the smash product are symmetric, Day convolution makes
symmetric sequences a symmetric monoidal category. Its unit is the zero sphere `S⁰` in level
zero and the point in every positive level, which receives no bijection from `Fin 0`.

Symmetric spectra are the modules over the commutative monoid of spheres in this symmetric
monoidal category.

## Main definitions

* `SymmetricSequence`: symmetric sequences of pointed simplicial sets, with the Day convolution
  product.
* The symmetric monoidal structure on `SymmetricSequence`, the instance
  `DayFunctor.symmetricCategory`.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Section 2.1.
-/

universe u

open CategoryTheory MonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

open scoped DayFunctor

/-- Symmetric sequences of pointed simplicial sets: functors from the finite-bijection groupoid
to pointed simplicial sets, with the Day convolution product along the block sum. -/
abbrev SymmetricSequence := FiniteBijection ⊛⥤ PointedSSet.{u}

namespace SymmetricSequence

open scoped ExternalProduct

instance hasDayConvolution (F G : FiniteBijection ⥤ PointedSSet.{u}) :
    (tensor FiniteBijection).HasPointwiseLeftKanExtension (F ⊠ G) :=
  inferInstance

instance hasDayConvolutionUnit :
    (Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ PointedSSet.{u}) :=
  inferInstance

instance preservesTensorLeft (v : PointedSSet.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape (CostructuredArrow (tensor FiniteBijection) d) (tensorLeft v) :=
  inferInstance

instance preservesTensorRight (v : PointedSSet.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape (CostructuredArrow (tensor FiniteBijection) d) (tensorRight v) :=
  inferInstance

instance preservesUnitTensorLeft (v : PointedSSet.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection) d) (tensorLeft v) :=
  inferInstance

instance preservesUnitTensorRight (v : PointedSSet.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection) d) (tensorRight v) :=
  inferInstance

instance preservesProdUnitTensorRight (v : PointedSSet.{u}) (d : FiniteBijection × FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 FiniteBijection).prod <| Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection) d)
      (tensorRight v) :=
  inferInstance

instance preservesTensorProdTensorRight (v : PointedSSet.{u}) (d : FiniteBijection × FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow ((tensor FiniteBijection).prod (𝟭 FiniteBijection)) d) (tensorRight v) :=
  inferInstance

end SymmetricSequence

/- Day convolution makes symmetric sequences of pointed simplicial sets a symmetric monoidal
category, through the instance `DayFunctor.symmetricCategory`. -/

end StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
