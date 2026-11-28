/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.Comparison
public import StableAdams.Topology.Sheaves.Leray.R1ClassMap
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.Restriction
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree-one comparison on section-cohomology classes

`classToR P η wη W : H¹(P^•(W)) ⟶ R¹(W)` presents `R¹` as the sheafification of degree-one
section cohomology; for `P = σ_* I^•` it is the source of `genClassToR`. This file computes the
maps `rOneMap` and `rOneToMap` of the two-row `R¹` on such classes:

* `secCocycMap`, `secHMap` (generic): a map of complexes in degrees `0, 1, 2` induces a map of degree-one section
  cohomology `H¹(P^•(W)) ⟶ H¹(P'^•(W))`;
* `liftK_zMap`, **`classToR_rOneMap`**: `classToR` is natural for `rOneMap`;
* `liftK_kerInv`, **`classToR_rOneToMap`**: for `G = f_*` (kernel-preserving), `rOneToMap` carries the class
  of a cocycle of `f_* Q^•` over `W` to the class of the same cocycle of `Q^•` over `f⁻¹W`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section secMap

variable {Y : TopCat.{0}} {P P' : CochainComplex (OSh Y) ℕ} {F F' : OSh Y}
  (η : F ⟶ P.X 0) (wη : η ≫ P.d 0 1 = 0) (η' : F' ⟶ P'.X 0) (wη' : η' ≫ P'.d 0 1 = 0)
  (ψ : F ⟶ F') (f0 : P.X 0 ⟶ P'.X 0) (f1 : P.X 1 ⟶ P'.X 1) (f2 : P.X 2 ⟶ P'.X 2)
  (h0 : η ≫ f0 = ψ ≫ η') (h01 : P.d 0 1 ≫ f1 = f0 ≫ P'.d 0 1) (h12 : P.d 1 2 ≫ f2 = f1 ≫ P'.d 1 2)

include h12 in
/-- The induced map of degree-one cocycle sections. -/
def secCocycMap (W : Opens Y) : secCocyc P W 1 →+ secCocyc P' W 1 where
  toFun z := ⟨f1.hom.app (op W) z.1, by
    change ((f1 ≫ P'.d 1 2).hom.app (op W)) z.1 = 0
    rw [← h12]
    change f2.hom.app (op W) ((P.d 1 2).hom.app (op W) z.1) = 0
    rw [show (P.d 1 2).hom.app (op W) z.1 = 0 from z.2, map_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

include h01 in
/-- **The induced map of degree-one section cohomology.** -/
def secHMap (W : Opens Y) : secH P W 1 →+ secH P' W 1 :=
  QuotientAddGroup.map _ _ (secCocycMap f1 f2 h12 W) (by
    rintro ⟨z, hz⟩ ⟨b, hb⟩
    refine ⟨f0.hom.app (op W) b, ?_⟩
    change ((f0 ≫ P'.d 0 1).hom.app (op W)) b = f1.hom.app (op W) z
    rw [← h01]
    change f1.hom.app (op W) ((P.d 0 1).hom.app (op W) b) = f1.hom.app (op W) z
    exact congrArg _ hb)

lemma liftK_zMap (W : Opens Y) (z : secCocyc P W 1) :
    (zMap f1 f2 h12).hom.app (op W) (liftK P W z) = liftK P' W (secCocycMap f1 f2 h12 W z) := by
  apply liftK_unique
  change ((zMap f1 f2 h12 ≫ kernel.ι (P'.d 1 2)).hom.app (op W)) (liftK P W z) = f1.hom.app (op W) z.1
  rw [zMap, kernel.lift_ι]
  change f1.hom.app (op W) ((kernel.ι (P.d 1 2)).hom.app (op W) (liftK P W z)) = _
  rw [liftK_spec]

/-- **`classToR` is natural for `rOneMap`.** -/
theorem classToR_rOneMap (W : Opens Y) (x : secH P W 1) :
    (rOneMap η wη η' wη' ψ f0 f1 f2 h0 h01 h12).hom.app (op W) (classToR P η wη W x) =
      classToR P' η' wη' W (secHMap f0 f1 f2 h01 h12 W x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change (rOneMap η wη η' wη' ψ f0 f1 f2 h0 h01 h12).hom.app (op W)
        ((cokernel.π (TwoRow.bToZ P η wη)).hom.app (op W) (liftK P W z)) =
      (cokernel.π (TwoRow.bToZ P' η' wη')).hom.app (op W) (liftK P' W (secCocycMap f1 f2 h12 W z))
    rw [← liftK_zMap]
    exact congrArg (fun φ => φ.hom.app (op W) (liftK P W z)) (π_rOneMap η wη η' wη' ψ f0 f1 f2 h0 h01 h12)

end secMap

section push

variable {X Y : TopCat.{0}} (f : X ⟶ Y) [(pushF f).Additive] (Q : CochainComplex (OSh X) ℕ)
  [PreservesLimit (parallelPair (Q.d 1 2) 0) (pushF f)] {F : OSh X} (η : F ⟶ Q.X 0) (wη : η ≫ Q.d 0 1 = 0)

lemma liftK_kerInv (W : Opens Y) (z : secCocyc ((pushF f).mapHomologicalComplex _ |>.obj Q) W 1) :
    (PreservesKernel.iso (pushF f) (Q.d 1 2)).inv.hom.app (op W)
        (liftK ((pushF f).mapHomologicalComplex _ |>.obj Q) W z) =
      liftK Q ((Opens.map f).obj W) z := by
  apply liftK_unique
  change (((PreservesKernel.iso (pushF f) (Q.d 1 2)).inv ≫ (pushF f).map (kernel.ι (Q.d 1 2))).hom.app (op W))
    (liftK ((pushF f).mapHomologicalComplex _ |>.obj Q) W z) = z.1
  rw [kerInv_ι]
  exact liftK_spec _ W z

/-- **`rOneToMap` on classes: a cocycle of `f_* Q^•` over `W` is the same cocycle of `Q^•` over `f⁻¹ W`.** -/
theorem classToR_rOneToMap (W : Opens Y) (x : secH ((pushF f).mapHomologicalComplex _ |>.obj Q) W 1) :
    (rOneToMap (pushF f) Q η wη).hom.app (op W)
        (classToR ((pushF f).mapHomologicalComplex _ |>.obj Q) ((pushF f).map η) (mapη_d (pushF f) Q η wη) W x) =
      classToR Q η wη ((Opens.map f).obj W) x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change (rOneToMap (pushF f) Q η wη).hom.app (op W)
        ((cokernel.π (TwoRow.bToZ ((pushF f).mapHomologicalComplex _ |>.obj Q) ((pushF f).map η)
          (mapη_d (pushF f) Q η wη))).hom.app (op W) (liftK ((pushF f).mapHomologicalComplex _ |>.obj Q) W z)) =
      (cokernel.π (TwoRow.bToZ Q η wη)).hom.app (op ((Opens.map f).obj W)) (liftK Q ((Opens.map f).obj W) z)
    rw [← liftK_kerInv]
    have := congrArg (fun φ => φ.hom.app (op W) (liftK ((pushF f).mapHomologicalComplex _ |>.obj Q) W z))
      (cokernel.π_desc _ ((PreservesKernel.iso (pushF f) (Q.d 1 2)).inv ≫
        (pushF f).map (cokernel.π (TwoRow.bToZ Q η wη))) (rOneToMap_vanish (pushF f) Q η wη))
    exact this

end push

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
