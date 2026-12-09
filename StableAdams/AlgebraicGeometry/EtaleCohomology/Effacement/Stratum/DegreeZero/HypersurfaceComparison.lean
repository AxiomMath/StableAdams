/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.SingularCohomology.DegreeZero
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BadLocus
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.LocalSystem
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.RestrictionSerreFibration
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Germ
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.SingularCohomology.DegreeZeroRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sections of the constant sheaf as singular `H⁰`, and the inclusion of the stratum

* `sing0 B U`: the additive identification `k(U) ≃+ H⁰(U; k)` of sections of the constant sheaf on
  the points of a finite-type algebra with singular `H⁰`. It combines `secEquiv`, Mathlib
  `Ext.addEquiv₀` and `affPtConstExtEquivZero`. `sing0_eq` relates it to `secExt`, and `sing0_res`
  gives its naturality.
* `finiteType_restrQuot`: the reduced restricted algebra `A ⧸ √(G' δ)` (`restrRad`) is of finite
  type over `ℂ`.
* `iZ δ`: the inclusion `Z = {δ = 0} → ℂ^{m'+1}`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section sing

variable (k : Type) [Field k] (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]

/-- **Sections of the constant sheaf are singular `H⁰`, additively.** -/
def sing0 (U : Opens (TopCat.of (AffPt B))) :
    (kX k B).obj.obj (op U) ≃+ ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) 0 :=
  (secEquiv U (kX k B)).symm.trans ((Ext.addEquiv₀ (X := freeOpen U) (Y := kX k B)).symm.trans
    (affPtConstExtEquivZero k U))

lemma sing0_eq (U : Opens (TopCat.of (AffPt B))) (s : (kX k B).obj.obj (op U)) :
    sing0 k B U s = affPtConstExtEquivZero k U (secExt (kX k B) U s) := rfl

/-- **Naturality of `sing0`.** -/
lemma sing0_res {V U : Opens (TopCat.of (AffPt B))} (h : V ≤ U) (s : (kX k B).obj.obj (op U)) :
    sing0 k B V ((kX k B).obj.map (homOfLE h).op s) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp (homOfLE h))) 0 (sing0 k B U s) := by
  have e1 := extRes_secExt (kX k B) h s
  have e2 := affPtConstExtEquivZero_natural k (homOfLE h) (secExt (kX k B) U s)
  exact (congrArg (affPtConstExtEquivZero k V) e1.symm).trans e2

end sing

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

/-- The restricted algebra is of finite type. -/
instance finiteType_restrQuot : Algebra.FiniteType ℂ (A ⧸ restrRad G' δ) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)

/-- The inclusion `Z ⊆ ℂ^{m'+1}`. -/
abbrev iZ : TopCat.of (zeroSet δ) ⟶ TopCat.of (Fin (m' + 1) → ℂ) := zIncl (Bs := TopCat.of (Fin (m' + 1) → ℂ)) (zeroSet δ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
