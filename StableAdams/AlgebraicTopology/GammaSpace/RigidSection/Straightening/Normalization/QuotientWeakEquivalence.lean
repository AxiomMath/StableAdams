module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.SubcomplexCollapse
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Contractible
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.UniversalPropertyGeneral
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.UniversalProperty
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.Algebra.Homology.UpperTruncation
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.SpecialValues
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.BasepointIndependence
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointConjugacy
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingularDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Coordinates
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.NerveDiagram

@[expose] public section

/-!
# `𝒫_p` of a weakly contractible simplicial set is weakly contractible

* `weq_unit_pt`: the unit `Δ[0] → 𝒫_p Δ[0]` is a weak equivalence, so `𝒫_p Δ[0]` is weakly
  contractible (`weq_toPt_pU_pt`);
* `weq_toPt_pU`: `𝒫_p K` is weakly contractible whenever `K` is.
-/

open CategoryTheory Limits Simplicial SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair
  StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.ForwardMay
  StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-- The realization of `Δ[0]` is a point. -/
@[instance_reducible]
def uniqueRealPt : Unique (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
  (SimplexCategory.toTopHomeo.{u} ⦋0⦌).toEquiv.unique

instance simplyConnected_realPt : SimplyConnectedSpace (SSet.toTop.obj (Δ[0] : SSet.{u})) := by
  let _ := uniqueRealPt.{u}
  infer_instance

variable (p : ℕ) [_root_.Fact p.Prime]

/-- **The unit `Δ[0] → 𝒫_p Δ[0]` is a weak equivalence.** -/
theorem weq_unit_pt : SSetW.IsWeakEquivalence ((varthetaNat p).app (Δ[0] : SSet.{u})) := by
  obtain ⟨v⟩ : Nonempty ((Δ[0] : SSet.{u}) _⦋0⦌) := ⟨SSet.stdSimplex.const _ 0 _⟩
  have hpt : ∀ (n : ℕ) (w : (Δ[0] : SSet.{u}) _⦋0⦌), Subsingleton (KanCx.π (Δ[0] : SSet.{u}) n w) :=
    fun n w => subsingleton_π_stdSimplex_zero n w
  obtain ⟨hsc, hsub⟩ := pU_point p v
  have hθ : IsCubicalWeakEquivalence (thetaPU p (Δ[0] : SSet.{u})).hom := by
    refine isCubicalWeakEquivalence_of_simplyConnected _ (realPt (Δ[0] : SSet.{u}) v) fun k => ?_
    have := hpt (k + 2) v
    have : Subsingleton (π_ (k + 2) (SSet.toTop.obj (Δ[0] : SSet.{u})) (realPt (Δ[0] : SSet.{u}) v)) :=
      (realPiMulEquiv (Δ[0] : SSet.{u}) v (k + 1)).symm.injective.subsingleton
    have := hsub k
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨1, Subsingleton.elim _ _⟩⟩
  have hθW := StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hθ
  change IsWeakHomotopyEquivalence (varthetaR p (Δ[0] : SSet.{u}))
  refine IsWeakHomotopyEquivalence.of_comp_left
    (KanQuillen.isWeakHomotopyEquivalence_counit (PUp p (Δ[0] : SSet.{u}))) ?_
  change IsWeakHomotopyEquivalence ((epsPU p (Δ[0] : SSet.{u})).comp (varthetaR p (Δ[0] : SSet.{u})))
  rw [epsPU_varthetaR]
  exact hθW

/-- `𝒫_p Δ[0]` is weakly contractible. -/
theorem weq_toPt_pU_pt : SSetW.IsWeakEquivalence (toPt ((pUFunctor p).obj (Δ[0] : SSet.{u}))) := by
  refine SSetW.IsWeakEquivalence.of_comp_right (weq_unit_pt p) ?_
  rw [show (varthetaNat p).app (Δ[0] : SSet.{u}) ≫ toPt _ = 𝟙 _ from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact SSetW.isWeakEquivalence_id _

/-- **`𝒫_p` of a weakly contractible simplicial set is weakly contractible.** -/
theorem weq_toPt_pU (K : SSet.{u}) (x : K _⦋0⦌) (hK : SSetW.IsWeakEquivalence (toPt K)) :
    SSetW.IsWeakEquivalence (toPt ((pUFunctor p).obj K)) := by
  have h1 : SSetW.IsWeakEquivalence ((pUFunctor p).map (toPt K)) :=
    StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
      (isCubicalWeakEquivalence_realSing (PUMap p (toPt K)) (weq_PUMap_toPt p K x hK))
  rw [show toPt ((pUFunctor p).obj K) = (pUFunctor p).map (toPt K) ≫ toPt _ from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact h1.comp (weq_toPt_pU_pt p)

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {I : NatGrade A a₀}

end StableAdams.ArithmeticFractureSquare.ModP
