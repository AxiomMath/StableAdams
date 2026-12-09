module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.VerticalCorrection
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.TransportLabel
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The literal frame return itself follows the marked section. -/

open CategoryTheory Opposite Simplicial AlgebraicGeometry Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.RankOneFiberDegree StableAdams.SectionedSmashFibration.Fibrewise

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

universe u

/-- Evaluation of a continuous frame at its own mark forces the specified
transport to preserve the section at every time. -/
theorem rf_principal_frame_transport_section_of_eval
    {Yf : CWFactors.{u} 1} {D : Rig 1 ⥤ TopCat.{u}}
    (β : C(I, Bse D)) (fa : PE Yf D) (hfa : bP Yf D fa = β 0)
    (T : ∀ j : Fin 1, C(Fib D (sing j) (β 0) × I, D.obj (sing j)))
    (τ : C(I, PE Yf D)) (hb : ∀ t, bP Yf D (τ t) = β t)
    (hval : ∀ (j : Fin 1) (t : I) (z : Yf.Y j),
      (WithGeneratedByTopology.equiv (τ t)).1.1 (sing j) (ins Yf j z) =
        T j (initialFrameMap β fa hfa j z, t))
    (j : Fin 1) (t : I) :
    T j (secF D (sing j) (β 0), t) = sec D (sing j) (β t) := by
  have h := hval j t (Yf.y₀ j)
  rw [(initialFrameMap_pointed β fa hfa j).1] at h
  let c := ContinuousMap.const I (β t)
  have hτ := congrArg Subtype.val ((initialFrameMap_pointed c (τ t) (hb t) j).1)
  exact h.symm.trans hτ

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime]
  (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R" => Constr.RF.obj Bpre
local notation "U" => zeroRS 1
local notation "D" => (R).X.sec 1 rankOne ⋙ SSet.toTop
local notation "L" => ((Bpre).X.sec 1 rankOne).obj U
local notation "ηsec" => (StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (Constr.ηR.app Bpre) 1 rankOne).app U
local notation "i" => (rankOneZeroSectionIso p E eP eS eE e₁ e₃).hom

local notation "J" => op ⦋0⦌
local notation "α" => f₁ p E eP eS eE e₁ e₃
local notation "ψ" => Constr.RF.map (psiAFSTop p E eP eS eE e₁ e₃)
local notation "φ" => (ψ).φ 1 rankOne U
local notation "y" x => (ηsec ≫ i).app J x

local notation "iso" => rankOneZeroSectionIso p E eP eS eE e₁ e₃

local notation "Y" X => rankOneFactors X rankOne
local notation "Φ" => realSections ψ 1 rankOne

local notation "F" X => PE (Y X) D
local notation "b" x => SSet.toTop.map ηsec (vertex x)

local notation "d₁" => op ⦋1⦌

local notation "ψpre" => psiAFSTop p E eP eS eE e₁ e₃

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The transport witness in the literal frame construction retains the
section equation for the same path and the same returned label. -/
theorem rf_principal_frame_transport_label_section
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (Y X) D)
    (hψ : ∀ j z, IsCubicalWeakEquivalence (fibφ Φ j z))
    (x : (L).obj J) (f : PFib H (b x))
    (c : Path (vertex ((α).app J (y x))) (vertex (y x)))
    (w : ∀ j : Fin 1, C(Fib D (sing j) (b x), (Y X).Y j))
    (hw : ∀ j, IsPtdHE (w j) (secF D (sing j) (b x)) ((Y X).y₀ j))
    (K : ∀ j, ((initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
        (show bP (Y X) D f.val = b x from bF_pNat H f) j).comp (w j)).HomotopyRel
          (ContinuousMap.id _) {secF D (sing j) (b x)}) :
    let β : C(I, Bse D) := (SSet.toTop.map (iso).inv).hom.comp c.toContinuousMap
    let fa := postP Φ H hψ f.val
    ∃ (hstart : β 0 = realizedSectionMap ψ 1 rankOne U (b x)) (hreturn : β 1 = b x)
      (T : ∀ j : Fin 1, C(Fib D (sing j) (β 0) × I, (D).obj (sing j)))
      (hT : ∀ j z, pr D (sing j) (T j z) = β z.2)
      (τ : C(I, F X)) (hr : bP _ _ (τ 1) = b x),
      (∀ j z, T j (z, 0) = z.val) ∧
      (∀ j t, T j (secF D (sing j) (β 0), t) = sec D (sing j) (β t)) ∧
      τ 0 = fa ∧
      (∀ t, bP _ _ (τ t) = β t) ∧
      (∀ t, SSet.toTop.map i (bP _ _ (τ t)) = c t) ∧
      let g := rankOneF3_vertical_label Bpre X rankOne (b x) (τ 1) hr w hw
      (∀ j : Fin 1,
        let fwd : C((Y X).Y j, Fib D (sing j) (b x)) :=
          initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
            (show bP (Y X) D f.val = b x from bF_pNat H f) j
        let a := replacedFibreMapAlongTransport ψpre 1 rankOne (sing j) (b x) (b x)
          β (T j) (hT j) hstart hreturn
        ∀ z : (Y X).Y j, gt g j z = w j (a (fwd z))) ∧
      (∃ v : Path (τ 1) (actP g f.val),
        ∀ t, SSet.toTop.map i (bP _ _ (v t)) = vertex (y x)) ∧
      (frameJ Bpre X rankOne U).app d₁
        (correctedFrameSimplex Bpre X rankOne g f.val) = forwardFrameSimplex X rankOne g := by
  intro β fa
  obtain ⟨hβ₀, hβ₁, hfa, T, hT, h₀, τ, hr, hτ₀, hb, hc, hval, _, hlabel, hcorr, hedge, _⟩ :=
    rf_principal_frame_transport_label p E eP eS eE e₁ e₃ X H hψ x f c w hw K
  have hstart := hβ₀.trans (congrArg (SSet.toTop.map φ) (bF_pNat H f))
  exact ⟨hstart, hβ₁, T, hT, τ, hr, h₀,
    rf_principal_frame_transport_section_of_eval β fa hfa T τ hb hval,
    hτ₀, hb, hc, hlabel, hcorr, hedge⟩

end StableAdams.SectionedFibrationClassification.CBar
