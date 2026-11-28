module

/-
Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/CharClass/BundleBasic.lean (Apache License 2.0).
The source file has SHA256 bc13bfe1a364ae55ca2ab7a02636f0a5d4ec978cdcb1f6b0c7495b6464bafbc0.
-/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
A finite matrix model for complex vector bundles. A continuous family of
self-adjoint idempotents presents a subbundle of a trivial complex bundle.
This file establishes pullback, direct sum, and projection-model isomorphism
operations. It does not identify these families with Mathlib `VectorBundle`s,
form their Grothendieck group, or construct Bott/Adams operations.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

/-- A continuous family of orthogonal projections on a finite-dimensional
complex vector space. -/
structure ProjectionFamily (X : Type*) [TopologicalSpace X]
    (ι : Type*) [Fintype ι] where
  toFun : X → Matrix ι ι ℂ
  continuous_toFun : Continuous toFun
  isProjection : ∀ x, IsStarProjection (toFun x)

namespace ProjectionFamily

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

instance : FunLike (ProjectionFamily X ι) X (Matrix ι ι ℂ) where
  coe p := p.toFun
  coe_injective p q h := by
    cases p
    cases q
    congr

@[ext]
theorem ext {p q : ProjectionFamily X ι} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext p q h

protected theorem continuous (p : ProjectionFamily X ι) :
    Continuous (p : X → Matrix ι ι ℂ) := p.continuous_toFun

protected theorem isStarProjection (p : ProjectionFamily X ι) (x : X) :
    IsStarProjection (p x) := p.isProjection x

protected theorem mul_self (p : ProjectionFamily X ι) (x : X) :
    p x * p x = p x := (p.isStarProjection x).isIdempotentElem.eq

protected theorem conjTranspose_eq (p : ProjectionFamily X ι) (x : X) :
    (p x)ᴴ = p x := by
  rw [← Matrix.star_eq_conjTranspose]
  exact (p.isStarProjection x).isSelfAdjoint.star_eq

/-- The zero projection family. -/
def zero (X : Type*) [TopologicalSpace X] (ι : Type*) [Fintype ι] :
    ProjectionFamily X ι where
  toFun _ := 0
  continuous_toFun := continuous_const
  isProjection _ := IsStarProjection.zero _

/-- The projection family presenting the trivial full-rank bundle. -/
def trivial (X : Type*) [TopologicalSpace X] (ι : Type*)
    [Fintype ι] [DecidableEq ι] : ProjectionFamily X ι where
  toFun _ := 1
  continuous_toFun := continuous_const
  isProjection _ := IsStarProjection.one _

/-- Pull back a projection family along a continuous map. -/
def pullback (f : C(Y, X)) (p : ProjectionFamily X ι) :
    ProjectionFamily Y ι where
  toFun y := p (f y)
  continuous_toFun := p.continuous.comp f.continuous
  isProjection y := p.isStarProjection (f y)

@[simp]
theorem pullback_apply (f : C(Y, X)) (p : ProjectionFamily X ι) (y : Y) :
    pullback f p y = p (f y) := rfl

@[simp]
theorem pullback_id (p : ProjectionFamily X ι) :
    pullback (ContinuousMap.id X) p = p := rfl

@[simp]
theorem pullback_comp (g : C(Z, Y)) (f : C(Y, X))
    (p : ProjectionFamily X ι) :
    pullback g (pullback f p) = pullback (f.comp g) p := rfl

end ProjectionFamily

/-- A continuous family of partial isometries identifying two projection
families, including families with different ambient dimensions. -/
structure ProjectionIso {X : Type*} [TopologicalSpace X]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ProjectionFamily X ι) (q : ProjectionFamily X κ) where
  hom : X → Matrix κ ι ℂ
  continuous_hom : Continuous hom
  adjoint_mul : ∀ x, (hom x)ᴴ * hom x = p x
  mul_adjoint : ∀ x, hom x * (hom x)ᴴ = q x

namespace ProjectionIso

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
variable {p : ProjectionFamily X ι} {q : ProjectionFamily X κ}

/-- The projection itself implements the identity isomorphism. -/
def refl (p : ProjectionFamily X ι) : ProjectionIso p p where
  hom x := p x
  continuous_hom := p.continuous
  adjoint_mul x := by rw [p.conjTranspose_eq x]; exact p.mul_self x
  mul_adjoint x := by rw [p.conjTranspose_eq x]; exact p.mul_self x

/-- Adjointing a partial isometry reverses a projection isomorphism. -/
def symm (e : ProjectionIso p q) : ProjectionIso q p where
  hom x := (e.hom x)ᴴ
  continuous_hom := e.continuous_hom.matrix_conjTranspose
  adjoint_mul x := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact e.mul_adjoint x
  mul_adjoint x := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact e.adjoint_mul x

/-- Composing partial isometries composes projection isomorphisms. -/
def trans {r : ProjectionFamily X ρ} (e : ProjectionIso p q)
    (f : ProjectionIso q r) : ProjectionIso p r where
  hom x := f.hom x * e.hom x
  continuous_hom := f.continuous_hom.matrix_mul e.continuous_hom
  adjoint_mul x := by
    rw [Matrix.conjTranspose_mul]
    calc
      (e.hom x)ᴴ * (f.hom x)ᴴ * (f.hom x * e.hom x)
          = (e.hom x)ᴴ * ((f.hom x)ᴴ * f.hom x) * e.hom x := by
              simp only [Matrix.mul_assoc]
      _ = (e.hom x)ᴴ * (e.hom x * (e.hom x)ᴴ) * e.hom x := by
              rw [f.adjoint_mul, e.mul_adjoint]
      _ = ((e.hom x)ᴴ * e.hom x) * ((e.hom x)ᴴ * e.hom x) := by
              simp only [Matrix.mul_assoc]
      _ = p x * p x := by rw [e.adjoint_mul]
      _ = p x := p.mul_self x
  mul_adjoint x := by
    rw [Matrix.conjTranspose_mul]
    calc
      f.hom x * e.hom x * ((e.hom x)ᴴ * (f.hom x)ᴴ)
          = f.hom x * (e.hom x * (e.hom x)ᴴ) * (f.hom x)ᴴ := by
              simp only [Matrix.mul_assoc]
      _ = f.hom x * ((f.hom x)ᴴ * f.hom x) * (f.hom x)ᴴ := by
              rw [e.mul_adjoint, f.adjoint_mul]
      _ = (f.hom x * (f.hom x)ᴴ) * (f.hom x * (f.hom x)ᴴ) := by
              simp only [Matrix.mul_assoc]
      _ = r x * r x := by rw [f.mul_adjoint]
      _ = r x := r.mul_self x

/-- Pull back a projection-model isomorphism along a continuous map. -/
def pullback (f : C(Y, X)) (e : ProjectionIso p q) :
    ProjectionIso (ProjectionFamily.pullback f p) (ProjectionFamily.pullback f q) where
  hom y := e.hom (f y)
  continuous_hom := e.continuous_hom.comp f.continuous
  adjoint_mul y := e.adjoint_mul (f y)
  mul_adjoint y := e.mul_adjoint (f y)

end ProjectionIso

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
