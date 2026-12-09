/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Leray.TwoRowSequence
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the two-row `R¹`

`rOneMap`: functoriality of the two-row `R¹ = Z¹ / B¹` (`TwoRow.rOne`). Maps of complexes in degrees
`0, 1, 2`, compatible with the augmentations, induce a map of `R¹`. `TwoRow.bSh` and the kernel `Z¹`
are mapped by `bMap` and `zMap`; `bToZ_zMap` and `π_rOneMap` are its formulas.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
 StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling
  AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section twoRow

variable {C : Type*} [Category C] [Abelian C] {P P' : CochainComplex C ℕ} {F F' : C}
  (η : F ⟶ P.X 0) (wη : η ≫ P.d 0 1 = 0) (η' : F' ⟶ P'.X 0) (wη' : η' ≫ P'.d 0 1 = 0)
  (ψ : F ⟶ F') (f0 : P.X 0 ⟶ P'.X 0) (f1 : P.X 1 ⟶ P'.X 1) (f2 : P.X 2 ⟶ P'.X 2)
  (h0 : η ≫ f0 = ψ ≫ η') (h01 : P.d 0 1 ≫ f1 = f0 ≫ P'.d 0 1) (h12 : P.d 1 2 ≫ f2 = f1 ≫ P'.d 1 2)

/-- The induced map of `B¹ = coker η`. -/
def bMap : TwoRow.bSh P η ⟶ TwoRow.bSh P' η' := cokernel.map η η' ψ f0 h0.symm

/-- The induced map of `Z¹ = ker(P¹ ⟶ P²)`. -/
def zMap : kernel (P.d 1 2) ⟶ kernel (P'.d 1 2) := kernel.map (P.d 1 2) (P'.d 1 2) f1 f2 h12

include h01 in
lemma bToZ_zMap :
    TwoRow.bToZ P η wη ≫ zMap f1 f2 h12 = bMap η η' ψ f0 h0 ≫ TwoRow.bToZ P' η' wη' := by
  apply (cancel_epi (cokernel.π η)).1
  apply (cancel_mono (kernel.ι (P'.d 1 2))).1
  simp only [Category.assoc, zMap, bMap, kernel.lift_ι, TwoRow.bToZ_ι, cokernel.π_desc,
    cokernel.π_desc_assoc]
  rw [← Category.assoc (TwoRow.bToZ P η wη), TwoRow.bToZ_ι, cokernel.π_desc_assoc, h01]

/-- **Functoriality of `R¹ = Z¹ / B¹`.** -/
def rOneMap : TwoRow.rOne P η wη ⟶ TwoRow.rOne P' η' wη' :=
  cokernel.map (TwoRow.bToZ P η wη) (TwoRow.bToZ P' η' wη') (bMap η η' ψ f0 h0) (zMap f1 f2 h12)
    (bToZ_zMap η wη η' wη' ψ f0 f1 f2 h0 h01 h12).symm

lemma π_rOneMap :
    cokernel.π (TwoRow.bToZ P η wη) ≫ rOneMap η wη η' wη' ψ f0 f1 f2 h0 h01 h12 =
      zMap f1 f2 h12 ≫ cokernel.π (TwoRow.bToZ P' η' wη') := by
  simp [rOneMap]

end twoRow

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
