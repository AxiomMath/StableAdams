module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.PointSet
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Cofiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set
open StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CWHEP
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

def productBad : Set (B s n × Cube k) :=
  (Set.range (i s n)) ×ˢ Set.univ ∪ Set.univ ×ˢ cubeBoundary k

abbrev productQuotient : TopCat.{0} := quot (TopCat.of (B s n × Cube k)) (productBad s n k)

abbrev generatorQuotient : TopCat.{0} :=
  quot (TopCat.of (jTarget.{0} s n k)) (Set.range (jMap.{0} s n k))

def targetToProduct : C(jTarget.{0} s n k, productQuotient s n k) :=
  smashDescPlus.{0} (bBase s n) (quotPt _ _)
    ((quotMap (TopCat.of (B s n × Cube k)) (productBad s n k)).hom.comp
      ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩)
    (fun t => quotMap_mem _ _ _ (Or.inl ⟨⟨sphereBase n, rfl⟩, trivial⟩))

theorem targetToProduct_tpt (b : B s n) (t : Cube k) :
    targetToProduct s n k (tpt.{0} s n k b t) =
      quotMap (TopCat.of (B s n × Cube k)) (productBad s n k) (b, t) := rfl

theorem targetToProduct_base :
    targetToProduct s n k (jTargetBase.{0} s n k) =
      quotPt (TopCat.of (B s n × Cube k)) (productBad s n k) := rfl

theorem targetToProduct_range (z : jTarget.{0} s n k)
    (hz : z ∈ Set.range (jMap.{0} s n k)) :
    targetToProduct s n k z = quotPt _ _ := by
  rcases (mem_range_jMap_iff s n k z).1 hz with rfl | ⟨b, t, ht, rfl⟩ | ⟨x, t, rfl⟩
  · exact targetToProduct_base s n k
  · rw [targetToProduct_tpt]
    exact quotMap_mem _ _ _ (Or.inr ⟨trivial, ht⟩)
  · rw [targetToProduct_tpt]
    exact quotMap_mem _ _ _ (Or.inl ⟨⟨x, rfl⟩, trivial⟩)

def generatorToProduct : C(generatorQuotient s n k, productQuotient s n k) :=
  ⟨Pushout.desc (targetToProduct s n k) (fun _ => quotPt _ _)
    (fun a => targetToProduct_range s n k a.1 a.2),
    Pushout.continuous_of (targetToProduct s n k).continuous continuous_const⟩

def productToGeneratorAux : C(B s n × Cube k, generatorQuotient s n k) :=
  (quotMap (TopCat.of (jTarget.{0} s n k)) (Set.range (jMap.{0} s n k))).hom.comp
    ⟨fun z => tpt.{0} s n k z.1 z.2, continuous_smk.{0} (bBase s n)⟩

theorem productToGeneratorAux_bad (z : B s n × Cube k) (hz : z ∈ productBad s n k) :
    productToGeneratorAux s n k z = quotPt _ _ := by
  apply quotMap_mem
  apply (mem_range_jMap_iff s n k _).2
  rcases hz with ⟨⟨x, hx⟩, -⟩ | ⟨-, ht⟩
  · exact Or.inr (Or.inr ⟨x, z.2, by rw [hx]; rfl⟩)
  · exact Or.inr (Or.inl ⟨z.1, z.2, ht, rfl⟩)

def productToGenerator : C(productQuotient s n k, generatorQuotient s n k) :=
  ⟨Pushout.desc (productToGeneratorAux s n k) (fun _ => quotPt _ _)
    (fun a => productToGeneratorAux_bad s n k a.1 a.2),
    Pushout.continuous_of (productToGeneratorAux s n k).continuous continuous_const⟩

theorem productToGenerator_generatorToProduct (z : generatorQuotient s n k) :
    productToGenerator s n k (generatorToProduct s n k z) = z := by
  induction z using Pushout.ind with
  | hB y =>
    rcases smash_cases.{0} (bBase s n) y with rfl | ⟨b, t, rfl⟩
    · change productToGenerator s n k (targetToProduct s n k (jTargetBase.{0} s n k)) = _
      rw [targetToProduct_base]
      exact (quotMap_mem (TopCat.of (jTarget.{0} s n k)) (Set.range (jMap.{0} s n k))
        (jTargetBase.{0} s n k) ⟨jSourceBase.{0} s n k, jMap_base s n k⟩).symm
    · rfl
  | hX z => rfl

theorem generatorToProduct_productToGenerator (z : productQuotient s n k) :
    generatorToProduct s n k (productToGenerator s n k z) = z := by
  induction z using Pushout.ind with
  | hB z => rfl
  | hX z => rfl

def generatorProductHomeo : generatorQuotient s n k ≃ₜ productQuotient s n k where
  toFun := generatorToProduct s n k
  invFun := productToGenerator s n k
  left_inv := productToGenerator_generatorToProduct s n k
  right_inv := generatorToProduct_productToGenerator s n k
  continuous_toFun := (generatorToProduct s n k).continuous
  continuous_invFun := (productToGenerator s n k).continuous

theorem generatorProductHomeo_point :
    generatorProductHomeo s n k (quotPt _ _) = quotPt _ _ := rfl

theorem generatorProductHomeo_tpt (b : B s n) (t : Cube k) :
    generatorProductHomeo s n k
      (quotMap (TopCat.of (jTarget.{0} s n k)) (Set.range (jMap.{0} s n k)) (tpt.{0} s n k b t)) =
      quotMap (TopCat.of (B s n × Cube k)) (productBad s n k) (b, t) := rfl

theorem generatorProductHomeo_symm_pair (b : B s n) (t : Cube k) :
    (generatorProductHomeo s n k).symm
      (quotMap (TopCat.of (B s n × Cube k)) (productBad s n k) (b, t)) =
      quotMap (TopCat.of (jTarget.{0} s n k)) (Set.range (jMap.{0} s n k)) (tpt.{0} s n k b t) := rfl

end StableAdams.LocalizedTwoSphere.LocalizationCells
