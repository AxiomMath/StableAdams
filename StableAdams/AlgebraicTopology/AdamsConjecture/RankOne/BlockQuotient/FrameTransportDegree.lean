module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FrameLiftDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.Lift

@[expose] public section

/-! The marked literal-frame return degree computed in its actual unary quotient. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace StableAdams.SectionedFibrationClassification.CBar

open private endomorphism_eq_nsmul_of_mono from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "pre" => AFS.afsObj (kapAn p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
local notation "ψ" => psiAFSTop p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Y" => (RF.obj pre).X
local notation "B" => SSet.toTop.obj (((Y).sec 1 rankOne).obj (zeroRS 1))
local notation "f₀" => realizedSectionMap (RF.map ψ) 1 rankOne (zeroRS 1)
local notation "P" j => realizedProjection (RF.obj pre) 1 rankOne (sing j)
local notation "T" j => SSet.toTop.obj (((Y).sec 1 rankOne).obj (sing j))
local notation "D" => (𝟙 (FinPt.of 1) : FinPt.Hom (FinPt.of 1) (FinPt.of 1))

/-- The exact marked unary endpoint has degree (q), as read on its
literal block quotient along the same return path. -/
theorem rf_principal_frame_marked_unary_lift_degree_via_block (hpq : p ≠ q) (j : Fin 1)
    (b : B) (γ : Path (f₀ b) b)
    (L : C(fiberTop (P j) b × I, T j)) (hL : ∀ z, (P j) (L z) = γ z.2)
    (h₀ : ∀ z, L (z, 0) = (replacedFibreMap ψ 1 rankOne (sing j) b z).val) :
    nH (RP.{1} p) 2 (TopCat.toSSet.map (fibreLiftEndpoint (P j) γ L hL)) = q • 𝟙 _ := by
  let Q := realizedBlockProjection Y D rankOne j
  let L' := replacedUnaryBlockLift rankOne j b L
  let hL' := replacedUnaryBlockLift_over rankOne j b γ L hL
  let g := fibreLiftEndpoint (P j) γ L hL
  let g' := fibreLiftEndpoint Q γ L' hL'
  let e := TopCat.isoOfHomeo (replacedUnaryBlockFibreHomeo pre rankOne j b)
  have hs : e.hom ≫ g' = g ≫ e.hom :=
    ConcreteCategory.hom_ext _ _ (replacedUnaryBlockLift_endpoint rankOne j b γ L hL)
  let eH := nH (RP.{1} p) 2 (TopCat.toSSet.map e.hom)
  let e' := weakSingularHomologyIso (RP.{1} p) 2 e.hom
    (isCubicalWeakEquivalence_homeomorph (replacedUnaryBlockFibreHomeo pre rankOne j b))
  have : IsIso eH := inferInstanceAs (IsIso e'.hom)
  have h := congrArg (fun g => nH (RP.{1} p) 2 (TopCat.toSSet.map g)) hs.symm
  rw [TopCat.toSSet.map_comp, nH_comp, TopCat.toSSet.map_comp, nH_comp] at h
  have hr : (MonoidGamma.push D rankOne).val j.succ = 1 := by
    rw [MonoidGamma.push_id]
    fin_cases j
    rfl
  have hq : nH (RP.{1} p) 2 (TopCat.toSSet.map g') = q • 𝟙 _ := by
    have he := rf_principal_frame_marked_block_lift_degree p q hpq D rankOne j b γ L' hL'
      (replacedUnaryBlockLift_zero rankOne j ψ b L h₀)
    let scalarAt (r : ℕ) : Prop :=
      nH (RP.{1} p) (2 * r) (TopCat.toSSet.map g') = q ^ r • 𝟙 _
    have he' : scalarAt 1 := hr ▸ (show scalarAt _ from he)
    simpa only [scalarAt, Nat.mul_one, pow_one] using he'
  exact endomorphism_eq_nsmul_of_mono eH _ _ q h hq

/-- The concrete frame-transport arrow has the same degree as its exact
strict endpoint on the actual unary quotient. -/
theorem rf_principal_frame_marked_unary_transport_degree_via_block (hpq : p ≠ q) (j : Fin 1)
    (b : B) (β : C(I, B)) (L : C(fiberTop (P j) (β 0) × I, T j))
    (hL : ∀ z, (P j) (L z) = β z.2) (h₀ : ∀ z, L (z, 0) = z.val)
    (hstart : β 0 = f₀ b) (hreturn : β 1 = b) :
    nH (RP.{1} p) 2 (TopCat.toSSet.map
      (replacedFibreMapAlongTransport ψ 1 rankOne (sing j) b b β L hL hstart hreturn)) = q • 𝟙 _ := by
  rw [replacedFibreMapAlongTransport_eq_fibreLiftEndpoint ψ 1 rankOne (sing j) b β L hstart b hL hreturn]
  exact rf_principal_frame_marked_unary_lift_degree_via_block p q hpq j b ⟨β, hstart, hreturn⟩ _
    (replacedTransportLift_over ψ 1 rankOne (sing j) b β L hstart hL)
    (replacedTransportLift_zero ψ 1 rankOne (sing j) b β L hstart h₀)

end StableAdams.SectionedFibrationClassification.CBar
