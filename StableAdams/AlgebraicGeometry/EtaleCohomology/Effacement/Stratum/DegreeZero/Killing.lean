/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.FiniteType
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Cohomology.FlasqueAcyclic
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.StalkVectorSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sections of the constant sheaf `𝔽_p` are `p`-torsion

`kX_section_nsmul_eq_zero`: every section of the constant sheaf `𝔽_p` on the points of a finite-type
`ℂ`-algebra is killed by `p`. Sections are `Ext⁰` classes (`secEquiv`, `Ext.addEquiv₀`), and
`ext_nsmul_eq_zero` applies.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
 StableAdams.AlgebraicPermutativeCategories.SheafComparison
 AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A} {δ : MvPolynomial (Fin (m' + 1)) ℂ}

variable {p : ℕ} [Fact p.Prime]

/-- Sections of `𝔽_p` are `p`-torsion. -/
lemma kX_section_nsmul_eq_zero {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (U : Opens (TopCat.of (AffPt B))) (s : (kX (ZMod p) B).obj.obj (op U)) : p • s = 0 := by
  have hK : p • 𝟙 (kX (ZMod p) B) = 0 := by
    change p • 𝟙 ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt B)))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod p))) = 0
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, nsmul_id_zmod, Functor.map_zero]
  let e : (kX (ZMod p) B).obj.obj (op U) ≃+ Ext.{0} (freeOpen U) (kX (ZMod p) B) 0 :=
    (secEquiv U (kX (ZMod p) B)).symm.trans (Ext.addEquiv₀ (X := freeOpen U) (Y := kX (ZMod p) B)).symm
  apply e.injective
  rw [map_nsmul, map_zero]
  exact ext_nsmul_eq_zero p hK _

variable (G' δ p)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
