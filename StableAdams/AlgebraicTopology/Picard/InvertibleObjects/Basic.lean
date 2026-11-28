module

public import StableAdams.AlgebraicTopology.Picard.GammaSpace.ComponentFunctor
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.SegalMonoid
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.KanFiber
import StableAdams.AlgebraicTopology.Picard.GammaSpace.UnitTransport
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.VertexTransport
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.InvertibleComponents

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hp : leftFibrations p)
variable (hm : CoCart.IsSymMonPresentation p)

abbrev F := ComponentSegal.functor p hp
abbrev vertex (n : ℕ) := (CommaRect.Eb p (CoCart.pt n) : SSet.{u}) _⦋0⦌

@[instance_reducible]
def componentMonoid : CommMonoid (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀ :=
  SegalTypes.commMonoid (F p hp) (ComponentSegal.segal_bijective p hp hm)

def IsInvertible (x : vertex p 1) : Prop :=
  letI := componentMonoid p hp hm
  IsUnit (π₀.mk x)

def baseMap {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) :
    CoCart.pt m ⟶ CoCart.pt n :=
  AsSmall.up.map (StableAdams.SectionedFibrationClassification.finPtOfGamma.map f)

def act {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) :
    (CommaRect.Eb p (CoCart.pt m) : SSet.{u}).π₀ →
      (CommaRect.Eb p (CoCart.pt n) : SSet.{u}).π₀ :=
  (F p hp).map f

def Lifted {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (x : vertex p m) (y : vertex p n) : Prop :=
  ∃ e : Δ[1] ⟶ E,
    e ≫ p = SSet.yonedaEquiv.symm
      (show CoCart.NFin.{u} _⦋1⦌ from ComposableArrows.mk₁ (baseMap f)) ∧
    stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p (CoCart.pt m)).ι ∧
    stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm y ≫ (CommaRect.Eb p (CoCart.pt n)).ι ∧
    PrefixSlice.IsCoCartesian p e

include hp in
theorem lifted_exists {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (x : vertex p m) : ∃ y : vertex p n, Lifted p f x y := by
  obtain ⟨y, e, heB, he0, he1, heC, _⟩ :=
    ComponentTransport.exists_transport_vertex p hp (baseMap f) x
  exact ⟨y, e, heB, he0, he1, heC⟩

theorem lifted_component {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (x : vertex p m) (y : vertex p n) (h : Lifted p f x y) :
    (F p hp).map f (π₀.mk x) = π₀.mk y := by
  obtain ⟨e, heB, he0, he1, _⟩ := h
  exact ComponentTransport.map_mk_of_edge p hp (baseMap f) e heB x y he0 he1

def Tensor (x y z : vertex p 1) : Prop :=
  ∃ w : vertex p 2,
    (F p hp).map (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 0) (π₀.mk w) = π₀.mk x ∧
    (F p hp).map (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 1) (π₀.mk w) = π₀.mk y ∧
    Lifted p (StableAdams.GammaSpaceHomotopyTheory.FinPt.fold 2) w z

def Unit (x : vertex p 1) : Prop :=
  ∃ z : vertex p 0, Lifted p (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero _) z x

include hm in
theorem tensor_exists (x y : vertex p 1) : ∃ z : vertex p 1, Tensor p hp x y z := by
  obtain ⟨w, hw0, hw1⟩ := SegalTypes.exists_two (F p hp)
    (ComponentSegal.segal_bijective p hp hm) (π₀.mk x) (π₀.mk y)
  obtain ⟨w, rfl⟩ := π₀.mk_surjective w
  obtain ⟨z, hz⟩ := lifted_exists p hp (StableAdams.GammaSpaceHomotopyTheory.FinPt.fold 2) w
  exact ⟨z, w, hw0, hw1, hz⟩

include hp hm in
theorem unit_exists : ∃ x : vertex p 1, Unit p x := by
  obtain ⟨z, hz⟩ := π₀.mk_surjective
    (SegalTypes.zero (F p hp) (ComponentSegal.segal_bijective p hp hm))
  obtain ⟨x, hx⟩ := lifted_exists p hp (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero _) z
  exact ⟨x, z, hx⟩

theorem tensor_component (x y z : vertex p 1) (h : Tensor p hp x y z) :
    letI := componentMonoid p hp hm
    π₀.mk x * π₀.mk y = π₀.mk z := by
  obtain ⟨w, hx, hy, hz⟩ := h
  exact (SegalTypes.mul_eq (F p hp) (ComponentSegal.segal_bijective p hp hm)
    (π₀.mk w) hx hy).trans (lifted_component p hp _ w z hz)

theorem unit_component (x : vertex p 1) (h : Unit p x) :
    letI := componentMonoid p hp hm
    π₀.mk x = 1 := by
  obtain ⟨z, hz⟩ := h
  have H := lifted_component p hp _ z x hz
  rw [SegalTypes.zero_unique (F p hp) (ComponentSegal.segal_bijective p hp hm) (π₀.mk z)] at H
  exact H.symm

theorem finite_transport {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (x : vertex p m) (y : vertex p n) (hxy : Lifted p f x y) :
    letI := componentMonoid p hp hm
    (∀ i : Fin m, IsUnit (act p hp (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj m i) (π₀.mk x))) →
      ∀ j : Fin n, IsUnit (act p hp (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj n j) (π₀.mk y)) := by
  let := componentMonoid p hp hm
  let : CommMonoid ((F p hp).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) := componentMonoid p hp hm
  intro hx
  have H := SegalTypes.all_units_transport (F p hp) (ComponentSegal.segal_bijective p hp hm) f _ hx
  exact (lifted_component p hp f x y hxy) ▸ H

theorem kan_components_iff {K : SSet.{u}} [KanComplex K] (x y : K _⦋0⦌) :
    π₀.mk x = π₀.mk y ↔ CTest.EqRel K x y := by
  constructor
  · intro h
    apply (CET.pi0_iff x y).mp
    exact congrArg (mapπ₀ (Core.kanToCore (𝟙 K))) h
  · rintro ⟨e, _⟩
    exact π₀.sound e

theorem isInvertible_iff_actual_inverse (x : vertex p 1) :
    letI := (show KanComplex (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}) from
      LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1)))
    IsInvertible p hp hm x ↔
      ∃ y z e : vertex p 1, Tensor p hp x y z ∧ Unit p e ∧
        CTest.EqRel (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}) z e := by
  let hkan : KanComplex (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}) :=
    LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1))
  let := componentMonoid p hp hm
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := (SegalTypes.component_inverse_iff (F p hp)
      (ComponentSegal.segal_bijective p hp hm) (π₀.mk x)).mp hx
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    obtain ⟨z, hz⟩ := tensor_exists p hp hm x y
    obtain ⟨e, he⟩ := unit_exists p hp hm
    refine ⟨y, z, e, hz, he, (kan_components_iff z e).mp ?_⟩
    exact (tensor_component p hp hm x y z hz).symm.trans
      (hb.trans (unit_component p hp hm e he).symm)
  · rintro ⟨y, z, e, hz, he, hze⟩
    apply (SegalTypes.component_inverse_iff (F p hp)
      (ComponentSegal.segal_bijective p hp hm) (π₀.mk x)).mpr
    refine ⟨π₀.mk y, ?_⟩
    exact (tensor_component p hp hm x y z hz).trans
      (((kan_components_iff z e).mpr hze).trans (unit_component p hp hm e he))

theorem invertible_of_equivalence (x y : vertex p 1)
    (h : letI := (show KanComplex (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}) from
      LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1)))
      CTest.EqRel (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}) x y)
    (hx : IsInvertible p hp hm x) : IsInvertible p hp hm y := by
  let := componentMonoid p hp hm
  obtain ⟨e, _⟩ := h
  change IsUnit (π₀.mk y)
  change IsUnit (π₀.mk x) at hx
  exact (π₀.sound e) ▸ hx

theorem unit_invertible (x : vertex p 1) (hx : Unit p x) : IsInvertible p hp hm x := by
  let := componentMonoid p hp hm
  change IsUnit (π₀.mk x)
  rw [unit_component p hp hm x hx]
  exact isUnit_one

theorem tensor_invertible (x y z : vertex p 1) (h : Tensor p hp x y z)
    (hx : IsInvertible p hp hm x) (hy : IsInvertible p hp hm y) :
    IsInvertible p hp hm z := by
  let := componentMonoid p hp hm
  change IsUnit (π₀.mk z)
  change IsUnit (π₀.mk x) at hx
  change IsUnit (π₀.mk y) at hy
  exact tensor_component p hp hm x y z h ▸ hx.mul hy

def componentUnit (x : vertex p 1) (hx : IsInvertible p hp hm x) :
    letI := componentMonoid p hp hm
    (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀ˣ := by
  let := componentMonoid p hp hm
  exact hx.unit

theorem componentUnit_val (x : vertex p 1) (hx : IsInvertible p hp hm x) :
    letI := componentMonoid p hp hm
    (componentUnit p hp hm x hx).val = π₀.mk x := by
  let := componentMonoid p hp hm
  exact hx.unit_spec

theorem every_unit_represented :
    letI := componentMonoid p hp hm
    ∀ a : (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀ˣ,
      ∃ x : vertex p 1, ∃ hx : IsInvertible p hp hm x, componentUnit p hp hm x hx = a := by
  let := componentMonoid p hp hm
  intro a
  obtain ⟨x, hx⟩ := π₀.mk_surjective a.val
  have hxi : IsInvertible p hp hm x := by
    change IsUnit (π₀.mk x)
    exact hx.symm ▸ a.isUnit
  refine ⟨x, hxi, Units.ext ?_⟩
  exact (componentUnit_val p hp hm x hxi).trans hx

end
end StableAdams.PicardGammaSpace.InvertibleComponents
