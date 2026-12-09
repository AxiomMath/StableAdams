module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.LatchingObject
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubset
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.KanFibration
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibrationIff
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Reedy
open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FiniteMatchingRealization

instance cgwhHasLimits : HasLimitsOfSize.{u, u} CGWH.{u} :=
  ⟨fun _ _ ↦ inferInstance⟩

theorem realization_serre {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (SSet.toTop.map p).hom :=
  (StableAdams.ArithmeticFractureSquare.OrdinarySerreCriterion.baseline_iff _).mp
    (StableAdams.GammaSpaceHomotopyTheory.Serre.fibration_toSSet_toTop p)

theorem serre_post_iso {E B C : TopCat.{u}} (p : E ⟶ B) (e : B ≅ C)
    (hp : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p.hom) :
    StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (p ≫ e.hom).hom := by
  let : Fibration (TopCat.toSSet.map p) :=
    (StableAdams.ArithmeticFractureSquare.OrdinarySerreCriterion.baseline_iff _).mpr hp
  apply (StableAdams.ArithmeticFractureSquare.OrdinarySerreCriterion.baseline_iff _).mp
  rw [Functor.map_comp]
  infer_instance

section Reedy

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

instance matchObjFinite [FinCategory R] (x : R) : Finite (MatchObj W₁ x) := by
  apply Finite.of_injective (fun a : MatchObj W₁ x ↦ (⟨a.tgt, a.hom⟩ : Σ t, x ⟶ t))
  rintro ⟨a, f, hf, nf⟩ ⟨b, g, hg, ng⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
  cases h₁
  cases h₂
  rfl

instance matchHomFinite [FinCategory R] (x : R) (a b : MatchObj W₁ x) :
    Finite (a ⟶ b) :=
  Finite.of_injective (fun f : a ⟶ b ↦ f.hom) (fun _ _ h ↦ MatchObj.hom_ext h)

instance matchFinCategory [FinCategory R] (x : R) : FinCategory (MatchObj W₁ x) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

variable (D : R ⥤ SSet.{u}) (x : R) [FinCategory (MatchObj W₁ x)]

def matchingComparison :
    realCGWH.obj (matchF r D x) ⟶ matchF r (D ⋙ realCGWH) x :=
  limit.post (matchDiag r (x := x) le_rfl ⋙ restr r D (r.deg x)) realCGWH

instance matchingComparison_isIso : IsIso (matchingComparison r D x) := by
  dsimp only [matchingComparison]
  infer_instance

def matchingIso : realCGWH.obj (matchF r D x) ≅ matchF r (D ⋙ realCGWH) x :=
  asIso (matchingComparison r D x)

def matchingHomeo : |matchF r D x| ≃ₜ cgwhToTop.obj (matchF r (D ⋙ realCGWH) x) :=
  TopCat.homeoOfIso (cgwhToTop.mapIso (matchingIso r D x))

instance matching_t2 : T2Space (cgwhToTop.obj (matchF r (D ⋙ realCGWH) x)) :=
  (matchingHomeo r D x).t2Space

end Reedy

section Rigid

variable {A : Type u} [DecidableEq A] [Finite A] (a₀ : A)

instance rigidSubsetFinite : Finite (RigidSubset A a₀) :=
  Finite.of_injective RigidSubset.carrier (fun _ _ h ↦ RigidSubset.ext h)

instance rigidHomFinite (S T : RigidSubset A a₀) : Finite (S ⟶ T) :=
  Finite.of_injective (fun f : S ⟶ T ↦ f.supp) (fun _ _ h ↦ RigidSubset.hom_ext h)

instance rigidFinCategory : FinCategory (RigidSubset A a₀) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

end Rigid

end StableAdams.GammaSpaceHomotopyTheory.FiniteMatchingRealization
