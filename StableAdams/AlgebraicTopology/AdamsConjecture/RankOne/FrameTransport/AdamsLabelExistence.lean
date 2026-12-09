module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.StrictToHomotopyFiberPi
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FiberHomeomorph
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.AdamsLabelHomotopyGroups
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The same native Adams label supplies the sphere degree in Theorem imp
and the actual unary quotient return on every based homotopy group. -/

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.RankOneFiberDegree StableAdams.SectionedSmashFibration.Fibrewise
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.RigidSubsetReedyRealization
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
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

local notation "d" => (𝟙 (FinPt.of 1) : FinPt.Hom (FinPt.of 1) (FinPt.of 1))
local notation "pre" => psiAFSTop p emb P Sm em em em
local notation "Q" j => realizedBlockProjection (R).X d rankOne j
local notation "f₀" => realizedSectionMap (Constr.RF.map pre) 1 rankOne U
local notation "FB" j => realizedProjection R 1 rankOne (sing j)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- A literal frame track with vertical label g, together with the pointed
action of that very label in the coordinates of its unary quotient fibre. -/
def IsPsiFrameBasedReturn (hpq : p ≠ q) (g : GK Y) : Prop :=
  ∃ (x : (L).obj J) (f : PFib (actualRankOneRigidHyp p q hpq) (b x))
    (c : Path (vertex ((α).app J (y x))) (vertex (y x)))
    (w : ∀ j : Fin 1, C(Fib D (sing j) (b x), (Y).Y j))
    (hw : ∀ j, IsPtdHE (w j) (secF D (sing j) (b x)) ((Y).y₀ j))
    (τ : C(I, PE Y D)) (hr : bP _ _ (τ 1) = b x),
    τ 0 = postP Φ (actualRankOneRigidHyp p q hpq) (actualAdams_fibφ_weak p q hpq) f.val ∧
    (∀ t, SSet.toTop.map i (bP _ _ (τ t)) = c t) ∧
    g = rankOneF3_vertical_label Bpre Xs rankOne (b x) (τ 1) hr w hw ∧
    let β := (SSet.toTop.map (rankOneZeroSectionIso p emb P Sm em em em).inv).hom.comp c.toContinuousMap
    ∃ (hstart : β 0 = f₀ (b x)) (hreturn : β 1 = b x),
      ∀ j : Fin 1,
        let F₀ := fiberTop (FB j) (b x)
        let F₁ := fiberTop (Q j) (b x)
        let z : F₁ := quotientPoint (R).X d rankOne j.succ (b x)
        let fwd : C((Y).Y j, F₀) :=
          initialFrameMap (Yf := Y) (E := D) (ContinuousMap.const I (b x)) f.val
            (show bP Y D f.val = b x from bF_pNat (actualRankOneRigidHyp p q hpq) f) j
        let e := replacedUnaryBlockFibreHomeo Bpre rankOne j (b x)
        let forward := (e : C(F₀, F₁)).comp fwd
        let back := (w j).comp (e.symm : C(F₁, F₀))
        let mark := (Y).y₀ j
        let label := toCM (gt g j)
        ∃ (hfwd : forward mark = z) (hback : back z = mark) (hl : label mark = mark),
          ∀ (k : ℕ) (v : HomotopyGroup (Fin k) ((Y).Y j) mark),
            StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map label hl v =
              StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map back hback
                (replacedBlockDerivedReturnOnStrictPi pre d rankOne j (b x) ⟨β, hstart, hreturn⟩ k
                  (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map forward hfwd v))

/-- One actual marked Adams label gives its corrected classifier edge, its
degree on second homology, and its based action in every dimension. -/
theorem psiFrameLabel_exists_with_basedPi (hpq : p ≠ q) :
    ∃ g, IsPsiFrameLabel p q hpq g ∧ IsPsiFrameBasedReturn p q hpq g := by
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
  obtain ⟨hstart, hreturn, τ, hr, h₀, hclock, hscalar, hbased, hcorr, hedge⟩ :=
    rf_principal_frame_literal_label_with_basedPi p q hpq Xs H hψ x f hc.somePath w hw
      (fun j ↦ (hwr j).some)
  refine ⟨_, ⟨x, f, w, hw, τ, hr, h₀, rfl, hscalar, hcorr, hedge⟩, ?_⟩
  exact ⟨x, f, hc.somePath, w, hw, τ, hr, h₀, hclock, rfl, hstart, hreturn, hbased⟩

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
