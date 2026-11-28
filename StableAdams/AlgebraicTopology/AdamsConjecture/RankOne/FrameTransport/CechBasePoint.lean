module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Discrete
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.Grade

@[expose] public section

open CategoryTheory Opposite Simplicial AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories
open StableAdams.EtaleHomotopyType
open StableAdams.ArithmeticFractureSquare

noncomputable section

namespace StableAdams.RankOneFiberDegree

/-- The identity geometric point in the original Čech nerve of `Spec ℂ`. -/
def complexIdentityCechPoint : 𝟙_ SSet.{0} ⟶ egal ℂ ℂ where
  app _ := TypeCat.ofHom (fun _ ↦ ⟨fun _ ↦ 𝟙 (Spec (CommRingCat.of ℂ)), fun _ _ ↦ rfl⟩)
  naturality _ _ _ := rfl

private def liftedTensorUnit : 𝟙_ SSet.{1} ⟶ SSet.uliftFunctor.{1, 0}.obj (𝟙_ SSet.{0}) where
  app _ := TypeCat.ofHom (fun _ ↦ ULift.up PUnit.unit)
  naturality _ _ _ := rfl

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kp" => etC ℂ Cp (constSpec ℂ)

/-- The identity geometric point in the original universe-one completed étale model. -/
def canonicalPaperPoint : 𝟙_ SSet.{1} ⟶ Kp :=
  liftedTensorUnit ≫ SSet.uliftFunctor.{1, 0}.map
    (complexIdentityCechPoint ≫ StableAdams.ArithmeticFractureSquare.Totalization.completionUnit₀ p (egal ℂ ℂ)) ≫
    (etSpecIso (k := ℂ) (Ω := ℂ) Cp).inv

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

section Observer
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
end Observer

end StableAdams.RankOneFiberDegree
