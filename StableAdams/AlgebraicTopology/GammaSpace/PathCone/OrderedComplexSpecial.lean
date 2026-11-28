module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.HomotopyLimitCone
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.DerivedPullback
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.CubicalConeNaturality
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper

@[expose] public section

/-!
# Specialness of pullbacks along BF fibrations

* `weakEquivalence_of_isPullback_map`: in a right proper model category, a strict map of pullback
  squares whose right legs are fibrations, weak on the three cospan vertices, is weak on the
  pullbacks (the one-fibration pullback comparison, through the homotopy-cartesian
  calculus);
* `ptF`: the chosen functorial (trivial cofibration, fibration) factorization of the pointed model;
* `isSpecial_of_isPullback`: a pullback `A ×_B E` along a BF fibration `E → B` of special diagrams
  is special: evaluation at `n₊` and the `n`-th power of evaluation at `1₊` are pullbacks along
  fibrations, the Segal maps form a strict map of these squares, and the comparison above applies.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
  MorphismProperty

universe v u

set_option linter.style.haveILetI false

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SpecialOrderedComplexCone

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

/-! ### The one-fibration pullback comparison -/

section Generic

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsRightProper C]
  (F : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

include F in
/-- **Weak invariance of pullbacks along fibrations** (right proper model category): a strict map
of pullback squares `P = A ×_D B → P' = A' ×_{D'} B'`, with `B → D`, `B' → D'` fibrations, weak
at `A, B, D`, is weak at `P`. -/
theorem weakEquivalence_of_isPullback_map {A B D P A' B' D' P' : C} {a : A ⟶ D} {b : B ⟶ D}
    {pa : P ⟶ A} {pb : P ⟶ B} {a' : A' ⟶ D'} {b' : B' ⟶ D'} {pa' : P' ⟶ A'} {pb' : P' ⟶ B'}
    (h : IsPullback pa pb a b) (h' : IsPullback pa' pb' a' b') [Fibration b] [Fibration b']
    (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D') (αP : P ⟶ P')
    (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b')
    (hA : pa ≫ αA = αP ≫ pa') (hB : pb ≫ αB = αP ≫ pb')
    [WeakEquivalence αA] [WeakEquivalence αB] [WeakEquivalence αD] : WeakEquivalence αP := by
  have hc : IsHomotopyCartesian F a b pa pb h.w := isHomotopyCartesian_of_isPullback F h
  have hc' : IsHomotopyCartesian F a' b' pa' pb' h'.w := isHomotopyCartesian_of_isPullback F h'
  have e := comparison_hPullbackMap F a b pa pb h.w a' b' pa' pb' h'.w αA αB αD αP wa wb hA hB
  have hm := weakEquivalence_hPullbackMap F a b a' b' αA αB αD wa wb
  have h1 : WeakEquivalence (comparison F a b pa pb h.w) := (weakEquivalence_iff _).2 hc
  have h2 : WeakEquivalence (comparison F a' b' pa' pb' h'.w) := (weakEquivalence_iff _).2 hc'
  have h3 : WeakEquivalence (αP ≫ comparison F a' b' pa' pb' h'.w) := by
    rw [← e]; infer_instance
  exact weakEquivalence_of_postcomp αP (comparison F a' b' pa' pb' h'.w)

end Generic

/-! ### Pointed simplicial sets -/

open PtSSet StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure

section Pointed

attribute [local instance] PointedSimplicialSetModel.PointedModel.modelCategory

instance : ProperModelDerivedPullback.IsRightProper PtSSet.{u} := PointedSimplicialSetModel.PointedModel.isRightProper

/-- The chosen functorial (trivial cofibration, fibration) factorization of the pointed model. -/
abbrev ptF : FunctorialFactorizationData (trivialCofibrations PtSSet.{u}) (fibrations PtSSet.{u}) :=
  PointedSimplicialSetModel.PointedModel.functorialFactorizationTrivCofFib
    (MorphismProperty.functorialFactorizationData _ _)

variable (A : PtSSet.{u})

end Pointed

attribute [local instance] bfModel

/-! ### Specialness of pullbacks along BF fibrations -/

section Pullback

attribute [local instance] PointedSimplicialSetModel.PointedModel.modelCategory

/-- **Pullbacks along BF fibrations of special diagrams are special.** For a pullback square
`V = A ×_B E` of reduced Γ-diagrams with `E → B` a BF fibration and `A, B, E` special, `V` is
special. -/
theorem isSpecial_of_isPullback {V A B E : GammaSpace.{u}} {fst : V ⟶ A} {snd : V ⟶ E}
    {a : A ⟶ B} {b : E ⟶ B} (h : IsPullback fst snd a b) [Fibration b]
    (hA : A.IsSpecial) (hB : B.IsSpecial) (hE : E.IsSpecial) : V.IsSpecial := by
  rw [isSpecial_iff_segP] at hA hB hE ⊢
  intro n
  haveI := hA n
  haveI := hB n
  haveI := hE n
  have hn := h.map (evalS (FinPt.of n))
  have h1 := isPullback_powMap (h.map (evalS (FinPt.of 1))) n
  haveI : Fibration ((evalS (FinPt.of n)).map b) := fibration_app b _
  haveI : Fibration ((evalS (FinPt.of 1)).map b) := fibration_app b _
  exact weakEquivalence_of_isPullback_map ptF hn h1 (segP A n) (segP E n) (segP B n) (segP V n)
    (segP_nat a n) (segP_nat b n) (segP_nat fst n) (segP_nat snd n)

end Pullback

open StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord
  StableAdams.GammaSpaceHomotopyTheory.TruncatedCubicalCone StableAdams.GammaSpaceHomotopyTheory.TruncatedCubicalCone.OrdT StableAdams.GammaSpaceHomotopyTheory.OrderedComplexCubeCoordinates StableAdams.GammaSpaceHomotopyTheory.OrderedComplexHomotopyLimit

end StableAdams.GammaSpaceHomotopyTheory.SpecialOrderedComplexCone

end
