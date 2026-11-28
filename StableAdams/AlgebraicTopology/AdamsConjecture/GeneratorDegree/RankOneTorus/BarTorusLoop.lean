module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.IntegralRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiberOverPoint

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.Bar StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open scoped MonoidalCategory

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private fibreAdams endpoints from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private intervalHomeo_end from StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private abbrev unaryFibre := (CategoryTheory.Arrow.mk (fibreAdams p q hpq)).left

private abbrev unaryReal := SSet.toTop.obj (unaryFibre p q hpq)
private abbrev unaryAdams := realizedEnd (fibreAdams p q hpq)
private abbrev unaryInterval := placCorrectedRankOneUnaryInterval p q hpq

private abbrev baseLeg : unaryFibre p q hpq ⟶ unaryInterval p q hpq :=
  pushout.inr (prodMap (𝟙 _) ends) (endpoints (fibreAdams p q hpq))

private abbrev intervalLeg : unaryFibre p q hpq ⊗ interval ⟶ unaryInterval p q hpq :=
  pushout.inl (prodMap (𝟙 _) ends) (endpoints (fibreAdams p q hpq))

private def atEnd (K : SSet.{1}) (i : Fin 2) : K ⟶ K ⊗ interval where
  app k := TypeCat.ofHom fun x => (x, endpoint i k)
  naturality _ _ _ := rfl

private def boundaryPoint (K : SSet.{1}) (b : Bool) : K ⟶ prodSSet K twoPoints where
  app _ := TypeCat.ofHom fun x => (x, ULift.up b)
  naturality _ _ _ := rfl

private theorem intervalLeg_boundary (b : Bool) :
    atEnd (unaryFibre p q hpq) (if b then 1 else 0) ≫ intervalLeg p q hpq =
      (if b then fibreAdams p q hpq else 𝟙 _) ≫ baseLeg p q hpq := by
  have h := congrArg (boundaryPoint (unaryFibre p q hpq) b ≫ ·)
    (pushout.condition (f := prodMap (𝟙 (unaryFibre p q hpq)) ends)
      (g := endpoints (fibreAdams p q hpq)))
  rw [← Category.assoc, ← Category.assoc] at h
  cases b <;> exact h

private theorem product_atEnd (K : SSet.{1}) (i : Fin 2) (z : SSet.toTop.obj K) :
    (productHomeoOfCompact K interval).symm (z, intervalHomeo (if i = 0 then 0 else 1)) =
      SSet.toTop.map (atEnd K i) z := by
  obtain ⟨n, a, w, rfl⟩ := exists_simplex z
  rw [simplex_naturality, productHomeoOfCompact_symm_apply, Equiv.symm_apply_eq,
    coordEquiv_apply, coord_simplex, intervalHomeo_end]
  refine Prod.ext rfl ?_
  change simplex (endpoint i (op ⦋0⦌)) default = simplex (endpoint i (op ⦋n⦌)) w
  exact ((simplex_map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (endpoint i (op ⦋0⦌)) w).trans
    (congrArg (fun w => simplex (endpoint i (op ⦋0⦌)) w) (Subsingleton.elim _ _))).symm

private abbrev unaryVertex := (SSet.toTop.map (baseLeg p q hpq)).hom

private def unaryPrism :
    C(unitInterval × unaryReal p q hpq, SSet.toTop.obj (unaryInterval p q hpq)) :=
  ⟨fun z => SSet.toTop.map (intervalLeg p q hpq)
      ((productHomeoOfCompact (unaryFibre p q hpq) interval).symm (z.2, intervalHomeo z.1)),
    (SSet.toTop.map (intervalLeg p q hpq)).hom.continuous.comp
      ((productHomeoOfCompact (unaryFibre p q hpq) interval).symm.continuous.comp
        (continuous_snd.prodMk (intervalHomeo.continuous.comp continuous_fst)))⟩

private theorem unaryPrism_end (b : Bool) (z : unaryReal p q hpq) :
    unaryPrism p q hpq ((if b then 1 else 0), z) =
      (SSet.toTop.map ((if b then fibreAdams p q hpq else 𝟙 _) ≫ baseLeg p q hpq)).hom z := by
  let K := unaryFibre p q hpq
  let i : Fin 2 := if b then 1 else 0
  let F := SSet.toTop.map (intervalLeg p q hpq)
  have hi : (if i = 0 then (0 : unitInterval) else 1) = (if b then 1 else 0) := by
    cases b <;> rfl
  have h := product_atEnd K i z
  rw [hi] at h
  change F ((productHomeoOfCompact K interval).symm (z, intervalHomeo (if b then 1 else 0))) = _
  refine (congrArg (fun w => F w) h).trans ?_
  change (SSet.toTop.map (intervalLeg p q hpq)) (SSet.toTop.map (atEnd K i) z) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun f => SSet.toTop.map f z) (intervalLeg_boundary p q hpq b)

/-- The ordinary mapping torus maps into the literal unary simplicial pushout on both whole legs. -/
def placCorrectedRankOneUnaryIntervalTorusMap :
    C(Torus (unaryAdams p q hpq), SSet.toTop.obj (unaryInterval p q hpq)) :=
  desc (unaryAdams p q hpq) (unaryVertex p q hpq) (unaryPrism p q hpq)
    (fun z => by
      have h := unaryPrism_end p q hpq false z
      simp only [Bool.false_eq_true, ite_false, Category.id_comp] at h
      exact h)
    (fun z => by
      have h := unaryPrism_end p q hpq true z
      simp only [ite_true, Functor.map_comp, ConcreteCategory.comp_apply] at h
      exact h)

theorem placCorrectedRankOneUnaryIntervalTorusMap_vertex (z : unaryReal p q hpq) :
    placCorrectedRankOneUnaryIntervalTorusMap p q hpq (StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus.vertex (unaryAdams p q hpq) z) =
      unaryVertex p q hpq z := rfl

theorem placCorrectedRankOneUnaryIntervalTorusMap_cylinder (t : unitInterval) (z : unaryReal p q hpq) :
    placCorrectedRankOneUnaryIntervalTorusMap p q hpq (cylinder (unaryAdams p q hpq) (t, z)) =
      unaryPrism p q hpq (t, z) := rfl

/-- The physical forward interval closed in the actual corrected unary base. -/
def placCorrectedRankOneUnaryForwardLoop (z : unaryReal p q hpq) (c : Path (unaryAdams p q hpq z) z) :
    Path (unaryVertex p q hpq z) (unaryVertex p q hpq z) :=
  (loop (unaryAdams p q hpq) z c).map (placCorrectedRankOneUnaryIntervalTorusMap p q hpq).continuous

end StableAdams.PLocalStableAdamsConjecture
