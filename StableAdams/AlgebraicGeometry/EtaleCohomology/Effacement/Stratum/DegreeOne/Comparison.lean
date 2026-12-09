/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Leray.FlasquePushforward
public import StableAdams.Topology.Sheaves.Leray.TwoRowSequence
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.HypersurfaceComparison
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The canonical map `R¹(G Q) ⟶ G(R¹ Q)` of the two-row `R¹`

* `rOneToMap` (generic): for an additive functor `G` preserving the kernel of `Q¹ ⟶ Q²`, the
  canonical map `R¹(G Q) ⟶ G(R¹ Q)` of the two-row `R¹`. The construction uses `PreservesKernel.iso`
  and `kernelComparison`; `rOneToMap_vanish` is the vanishing that makes it well defined.
* `isFiniteClosed_iZ` and the instances around it: for the inclusion `iZ δ` of the stratum
  `{δ = 0}`, the pushforward `pushF (iZ δ)` is additive, preserves homology and preserves finite
  limits.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (G : C ⥤ D) [G.Additive]
  (Q : CochainComplex C ℕ) [PreservesLimit (parallelPair (Q.d 1 2) 0) G]

lemma kerInv_ι : (PreservesKernel.iso G (Q.d 1 2)).inv ≫ G.map (kernel.ι (Q.d 1 2)) =
    kernel.ι (G.map (Q.d 1 2)) := by
  rw [Iso.inv_comp_eq, PreservesKernel.iso_hom, kernelComparison_comp_ι]

instance mono_map_kernel_ι : Mono (G.map (kernel.ι (Q.d 1 2))) := by
  rw [← kernelComparison_comp_ι, ← PreservesKernel.iso_hom]
  infer_instance

variable {X : C} (η : X ⟶ Q.X 0) (wη : η ≫ Q.d 0 1 = 0)

omit [PreservesLimit (parallelPair (Q.d 1 2) 0) G] in
include wη in
lemma mapη_d : G.map η ≫ ((G.mapHomologicalComplex _).obj Q).d 0 1 = 0 := by
  change G.map η ≫ G.map (Q.d 0 1) = 0
  rw [← G.map_comp, wη, G.map_zero]

include wη in
lemma rOneToMap_vanish :
    TwoRow.bToZ ((G.mapHomologicalComplex _).obj Q) (G.map η) (mapη_d G Q η wη) ≫
      ((PreservesKernel.iso G (Q.d 1 2)).inv ≫ G.map (cokernel.π (TwoRow.bToZ Q η wη))) = 0 := by
  apply (cancel_epi (cokernel.π (G.map η))).1
  rw [comp_zero]
  have key : cokernel.π (G.map η) ≫
      TwoRow.bToZ ((G.mapHomologicalComplex _).obj Q) (G.map η) (mapη_d G Q η wη) ≫
        (PreservesKernel.iso G (Q.d 1 2)).inv = G.map (cokernel.π η ≫ TwoRow.bToZ Q η wη) := by
    apply (cancel_mono (G.map (kernel.ι (Q.d 1 2)))).1
    rw [Category.assoc, Category.assoc, kerInv_ι]
    erw [TwoRow.bToZ_ι, cokernel.π_desc]
    rw [← G.map_comp, Category.assoc, TwoRow.bToZ_ι, cokernel.π_desc]
    rfl
  rw [← Category.assoc, ← Category.assoc, Category.assoc (cokernel.π (G.map η)), key, ← G.map_comp,
    Category.assoc, cokernel.condition, comp_zero, G.map_zero]

/-- **The canonical map `R¹(G Q) ⟶ G(R¹ Q)`.** -/
def rOneToMap :
    TwoRow.rOne ((G.mapHomologicalComplex _).obj Q) (G.map η) (mapη_d G Q η wη) ⟶ G.obj (TwoRow.rOne Q η wη) :=
  cokernel.desc _ ((PreservesKernel.iso G (Q.d 1 2)).inv ≫ G.map (cokernel.π (TwoRow.bToZ Q η wη)))
    (rOneToMap_vanish G Q η wη)

end generic

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

instance additive_pushF_iZ : (pushF (iZ δ)).Additive :=
  additive_pushforward (iZ δ)

lemma isFiniteClosed_iZ : IsFiniteClosed (iZ δ) :=
  isFiniteClosed_of_isClosedEmbedding
    ((isClosed_eq (MvPolynomial.continuous_eval δ) continuous_const).isClosedEmbedding_subtypeVal)

instance preservesHomology_pushF_iZ : (pushF (iZ δ)).PreservesHomology :=
  preservesHomology_pushforward _ (isFiniteClosed_iZ δ)

instance preservesFiniteLimits_pushF_iZ : PreservesFiniteLimits (pushF (iZ δ)) :=
  (pushF (iZ δ)).preservesFiniteLimits_of_preservesHomology

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
