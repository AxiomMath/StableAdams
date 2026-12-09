module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.RingTheory.Localization.AtPrime.IntModelRingEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.VerticalCorrection
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BaseSimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.AdamsLabelDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.Equivalence
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Hypotheses
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberModelInvariance
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `ψ^q` frame label of the rank-one fibre

The degree argument of Theorem `imp` supplies a transported rank-one frame, its
vertical label, and the corrected classifier edge. The left trace uses this
data to construct the return. The fold-coordinate calculation
`psiFrameLabel_hdeg` uses the same label.
-/

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.RankOneFiberDegree StableAdams.SectionedSmashFibration.Fibrewise
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.RigidSubsetReedyRealization
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "Xs" => singularLocalTwoSphere p
local notation "emb" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "P" => completedPointBaseVertex p
local notation "Sm" => pairingBaseVertex p
local notation "em" => etaleBaseVertex p
local notation "Bpre" => AFS.afsObj (kapAn p emb P Sm em em em)
local notation "R" => Constr.RF.obj Bpre
local notation "U" => zeroRS 1
local notation "J" => op ⦋0⦌
local notation "D" => (R).X.sec 1 rankOne ⋙ SSet.toTop
local notation "L" => ((Bpre).X.sec 1 rankOne).obj U
local notation "ηsec" => (secNat (Constr.ηR.app Bpre) 1 rankOne).app U
local notation "i" => (rankOneZeroSectionIso p emb P Sm em em em).hom
local notation "α" => f₁ p emb P Sm em em em
local notation "Φ" => realSections (Constr.RF.map (psiAFSTop p emb P Sm em em em)) 1 rankOne
local notation "Y" => rankOneFactors Xs rankOne
local notation "y" x => (ηsec ≫ i).app J x
local notation "b" x => SSet.toTop.map ηsec (vertex x)

/-- The standing rigid hypotheses for the actual RF rank-one fibre at the marked data. -/
theorem actualRankOneRigidHyp (hpq : p ≠ q) : RigidHyp Y D :=
  realizedRigidHyp R Xs (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq) 1 rankOne
    (RF_realized_reedy_serre Bpre 1 rankOne)

/-- The actual ψ^q is a weak equivalence on every strict fibre of the RF rank-one sections. -/
theorem actualAdams_fibφ_weak (hpq : p ≠ q) :
    ∀ j z, IsCubicalWeakEquivalence (fibφ Φ j z) := fun j z ↦
  StableAdams.SectionedFibrationInvariance.rigid_fibrewise_of_equivalence _ (fractureAdamsOperation_isEquiv p q hpq)
    (StableAdams.SectionedFibrationInvariance.RF_projection_kan _) (StableAdams.SectionedFibrationInvariance.RF_projection_kan _)
    1 rankOne j z _ rfl

/-- The replaced rank-one base is path connected (it is simply connected). -/
theorem actualRankOneBase_pathConnected (hpq : p ≠ q) :
    PathConnectedSpace (SSet.toTop.obj (((R).X.sec 1 rankOne).obj U)) := by
  have := rf_principal_frame_marked_base_simplyConnected p q hpq
  infer_instance

/-- The pre-replacement rank-one base has a vertex. -/
theorem actualRankOneBase_vertex (hpq : p ≠ q) : Nonempty ((L).obj J) := by
  have := actualRankOneBase_pathConnected p q hpq
  obtain ⟨z₀⟩ := (inferInstance : Nonempty (SSet.toTop.obj (((R).X.sec 1 rankOne).obj U)))
  obtain ⟨v, -⟩ := exists_joined_vertex z₀
  have hη : SSetW.IsWeakEquivalence ηsec :=
    (adams_top_afs p emb P Sm em em em).1 1 rankOne U
  obtain ⟨a, -⟩ := hη.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective a
  exact ⟨x⟩

/-- Every two points of the actual Fracture rank-one base are joined. -/
theorem actualFractureBase_joined (hpq : p ≠ q)
    (a₀ a₁ : SSet.toTop.obj (X₁ p emb P Sm em em em)) : Joined a₀ a₁ := by
  have := actualRankOneBase_pathConnected p q hpq
  let e := rankOneZeroSectionIso p emb P Sm em em em
  have hik (v : SSet.toTop.obj (X₁ p emb P Sm em em em)) :
      SSet.toTop.map e.hom (SSet.toTop.map e.inv v) = v := by
    have h := congrArg SSet.toTop.map e.inv_hom_id
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact ConcreteCategory.congr_hom h v
  have hj := (PathConnectedSpace.joined (SSet.toTop.map e.inv a₀)
    (SSet.toTop.map e.inv a₁)).map (SSet.toTop.map e.hom).hom.continuous
  rwa [hik, hik] at hj

/-- `g` is the vertical label of an actual ψ^q frame of the literal RF rank-one fibre
in the degree calculation of Theorem `imp`. -/
def IsPsiFrameLabel (hpq : p ≠ q) (g : GK (rankOneFactors (singularLocalTwoSphere p) rankOne)) :
    Prop :=
  ∃ (x : (L).obj J) (f : PFib (actualRankOneRigidHyp p q hpq) (b x))
    (w : ∀ j : Fin 1, C(Fib D (sing j) (b x), (Y).Y j))
    (hw : ∀ j, IsPtdHE (w j) (secF D (sing j) (b x)) ((Y).y₀ j))
    (τ : C(I, PE Y D)) (hr : bP _ _ (τ 1) = b x),
    τ 0 = postP Φ (actualRankOneRigidHyp p q hpq) (actualAdams_fibφ_weak p q hpq) f.val ∧
    g = rankOneF3_vertical_label Bpre Xs rankOne (b x) (τ 1) hr w hw ∧
    (∀ j : Fin 1, SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (toCM (gt g j))))
      (StableAdams.SuspendedPowerMapDegree.PLocalCoefficient.targetCoeff p) 2 = (q : ℤ) • 𝟙 _) ∧
    (∃ v : Path (τ 1) (actP g f.val),
      ∀ t, SSet.toTop.map i (bP _ _ (v t)) = vertex (y x)) ∧
    (frameJ Bpre Xs rankOne U).app (op ⦋1⦌)
      (correctedFrameSimplex Bpre Xs rankOne g f.val) = forwardFrameSimplex Xs rankOne g

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem psiFrameLabel_exists (hpq : p ≠ q) :
    ∃ g, IsPsiFrameLabel p q hpq g := by
  let H := actualRankOneRigidHyp p q hpq
  have hψ := actualAdams_fibφ_weak p q hpq
  obtain ⟨x⟩ := actualRankOneBase_vertex p q hpq
  obtain ⟨f⟩ := nonempty_PFib H (b x)
  have hc := actualFractureBase_joined p q hpq (vertex ((α).app J (y x))) (vertex (y x))
  have hinit := fun j : Fin 1 ↦ initialFrameMap_pointed (Yf := Y) (E := D)
    (ContinuousMap.const I (b x)) f.val (show bP Y D f.val = b x from bF_pNat H f) j
  choose w hw₀ hwl hwr using fun j ↦ (hinit j).2
  have hw : ∀ j, IsPtdHE (w j) (secF D (sing j) (b x)) ((Y).y₀ j) :=
    fun j ↦ ⟨hw₀ j, _, (hinit j).1, hwr j, hwl j⟩
  obtain ⟨τ, hr, hstart, -, hscalar, hcorr, hedge⟩ :=
    rf_principal_frame_literal_label_scalar p q hpq Xs H hψ x f hc.somePath w hw
      (fun j ↦ (hwr j).some)
  exact ⟨_, x, f, w, hw, τ, hr, hstart, rfl, hscalar, hcorr, hedge⟩

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
