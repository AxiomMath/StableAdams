/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Leray.R1AbelianSheaf
public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-one classes of the chosen injective resolution on sections

`injSec_flasque`: for a sheaf `F` and an open `U`, `injSec F U` sends the `Ext¹` class attached by
`flasqueCohEquivExtSucc` to a degree-one cohomology class `z` of the chosen injective resolution
`injRes F` to the section class `cohEquivSecH` of `z`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

lemma injSec_flasque {X : TopCat.{0}} (F : OSh X) (U : Opens X)
    (z : CoResolution.cohH (injRes F).cocomplex (freeOpen U) (0 + 1)) :
    injSec F U (flasqueCohEquivExtSucc (injRes F).cocomplex (injη F) (injη_d F) (mono_injη F) (injη_exact F)
      (injRes_exact F) (injRes_flasque F) U 0 z) = cohEquivSecH (injRes F).cocomplex U (0 + 1) z :=
  congrArg (cohEquivSecH (injRes F).cocomplex U (0 + 1)) (AddEquiv.symm_apply_apply
    (flasqueCohEquivExtSucc (injRes F).cocomplex (injη F) (injη_d F) (mono_injη F) (injη_exact F)
      (injRes_exact F) (injRes_flasque F) U 0) z)

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
