module

public import StableAdams.AlgebraicTopology.Completion.UniverseLift.Subsingleton
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.CanonicalArithmeticCospan
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreFibrationTransfer
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zero grade of `κ₂`: the target and rational inputs hold automatically

* `contractibleSpace_of_dsub`: a degreewise subsingleton simplicial set with a vertex has contractible realization
  (the projection `X ⊗ Δ[1] ⟶ X` is a homotopy from `𝟙` to the constant map);
* `isIso_of_dsub`: a map between degreewise subsingleton simplicial sets with a vertex in the source is an isomorphism;
* at the zero grade `I = 0` the collapsed sections are degreewise subsingleton, hence: simple connectivity
  and finite integral homology of the topological `GL(𝒟)` section (`sc_GU_zero`, `fin_GU_zero`) and the rational
  homology equivalence of every map between such sections, in particular of the topological
  `τ̃` (`rat_GU_zero`), hold, given a vertex of the source section.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.BKCompleteness
 StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- **A degreewise subsingleton simplicial set with a vertex has contractible realization.** -/
theorem contractibleSpace_of_dsub {X : SSet.{u}} (hX : DSub X) (x : X _⦋0⦌) : ContractibleSpace |X| := by
  have h0 : SSet.ι₀ ≫ CartesianMonoidalCategory.fst X (SSet.stdSimplex.obj ⦋1⦌) = 𝟙 X := SSet.ι₀_fst X
  have h1 : SSet.ι₁ ≫ CartesianMonoidalCategory.fst X (SSet.stdSimplex.obj ⦋1⦌) = SSet.const x :=
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => (hX k).elim _ _)
  rw [contractible_iff_id_nullhomotopic]
  have hom := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.homotopic_of_homotopy _ h0 h1
  rw [CategoryTheory.Functor.map_id, TopCat.hom_id] at hom
  obtain ⟨y⟩ : Nonempty |X| := ⟨SSet.toTop.map (SSet.yonedaEquiv.symm x) (Classical.arbitrary _)⟩
  refine ⟨SSet.toTop.map (SSet.const x : X ⟶ X) y, ?_⟩
  refine hom.trans (ContinuousMap.Homotopic.refl _ |>.trans ?_)
  convert ContinuousMap.Homotopic.refl _
  ext a
  exact StableAdams.GammaSpaceHomotopyTheory.KanQuillen.toTop_const_apply _ y a

/-- **A map between degreewise subsingleton simplicial sets with a vertex in the source is an isomorphism.** -/
theorem isIso_of_dsub {X Y : SSet.{u}} (hX : DSub X) (hY : DSub Y) (f : X ⟶ Y) (x : X _⦋0⦌) : IsIso f := by
  have : ∀ k, IsIso (f.app k) := fun k => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => (hX k).elim a b, fun b => ⟨X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op x,
      (hY k).elim _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

section Zero

variable {J : Type} [Category J] (W : J ⥤ SSet.{0}) {c : Prop} (hc : c) (j : J)

include hc in
theorem sc_GU_zero (y : ((GU W c).obj j) _⦋0⦌) : SimplyConnectedSpace (SSet.toTop.obj ((GU W c).obj j)) :=
  haveI : ContractibleSpace (SSet.toTop.obj ((GU W c).obj j)) :=
    contractibleSpace_of_dsub (X := (GU W c).obj j) (dsub_collapse hc _) y
  SimplyConnectedSpace.ofContractible _

include hc in
theorem fin_GU_zero (y : ((GU W c).obj j) _⦋0⦌) (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of (SSet.toTop.obj ((GU W c).obj j))) k) :=
  haveI : ContractibleSpace (SSet.toTop.obj ((GU W c).obj j)) :=
    contractibleSpace_of_dsub (X := (GU W c).obj j) (dsub_collapse hc _) y
  Module.Finite.iff_addGroup_fg.2 (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_contractible (ULift.{1} ℤ)
    StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fact_fg_uliftInt_transfers.out (SSet.toTop.obj ((GU W c).obj j)) k)

include hc in
theorem rat_GU_zero {W' : J ⥤ SSet.{0}} (f : GU W' c ⟶ GU W c) (x : ((GU W' c).obj j) _⦋0⦌) :
    IsRatHomologyEquiv (f.app j) :=
  haveI : IsIso (f.app j) :=
    isIso_of_dsub (X := (GU W' c).obj j) (Y := (GU W c).obj j) (dsub_collapse hc _) (dsub_collapse hc _) (f.app j) x
  isRatHomologyEquiv_of_isWeakEquivalence _ (SSetW.isWeakEquivalence_of_isIso (f.app j))

end Zero

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.ModP.Et
