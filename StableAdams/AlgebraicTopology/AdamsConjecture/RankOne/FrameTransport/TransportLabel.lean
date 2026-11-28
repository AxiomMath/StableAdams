module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.VerticalCorrection
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.VerticalCorrection
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.LabelEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BasePath
import StableAdams.Tactic.Extensions

@[expose] public section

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
local notation "W" => SSet.toTop.obj (((R).X.sec 1 rankOne).obj U)

local notation "ψpre" => psiAFSTop p E eP eS eE e₁ e₃
local notation "proj" j => realizedProjection R 1 rankOne (sing j)

private theorem transport_fibre_cast_val (j : Fin 1) {s t : Bse D}
    (h : s = t) (a : fiberTop (proj j) s) :
    ((eqToHom (congrArg (fiberTop (proj j)) h)) a).val = a.val := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem rf_principal_frame_transport_label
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
    ∃ (hβ₀ : β 0 = SSet.toTop.map φ (bP _ _ f.val)) (hβ₁ : β 1 = b x)
      (hfa : bP _ _ fa = β 0)
      (T : ∀ j : Fin 1, C(Fib D (sing j) (β 0) × I, (D).obj (sing j)))
      (hT : ∀ j z, pr D (sing j) (T j z) = β z.2),
      (∀ j z, T j (z, 0) = z.val) ∧
      ∃ (τ : C(I, F X)) (hr : bP _ _ (τ 1) = b x),
        τ 0 = fa ∧
        (∀ t, bP _ _ (τ t) = β t) ∧
        (∀ t, SSet.toTop.map i (bP _ _ (τ t)) = c t) ∧
        (∀ (j : Fin 1) (t : I) (z : (Y X).Y j),
          (WithGeneratedByTopology.equiv (τ t)).1.1 (sing j) (ins (Y X) j z) =
            T j (initialFrameMap β fa hfa j z, t)) ∧
        let g := rankOneF3_vertical_label Bpre X rankOne (b x) (τ 1) hr w hw
        let edge := correctedFrameSimplex Bpre X rankOne g f.val
        (∀ (j : Fin 1) (z : (Y X).Y j), gt g j z =
          w j ⟨T j (initialFrameMap β fa hfa j z, 1),
            (hT j (initialFrameMap β fa hfa j z, 1)).trans hβ₁⟩) ∧
        (∀ j : Fin 1,
          let fwd : C((Y X).Y j, Fib D (sing j) (b x)) :=
            initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
            (show bP (Y X) D f.val = b x from bF_pNat H f) j
          let hstart : β 0 = realizedSectionMap ψ 1 rankOne U (b x) :=
            hβ₀.trans (congrArg (SSet.toTop.map φ) (bF_pNat H f))
          let a := replacedFibreMapAlongTransport ψpre 1 rankOne (sing j) (b x) (b x)
            β (T j) (hT j) hstart hβ₁
          ∀ z : (Y X).Y j, gt g j z = w j (a (fwd z))) ∧
        (∃ v : Path (τ 1) (actP g f.val),
          ∀ t, SSet.toTop.map i (bP _ _ (v t)) = vertex (y x)) ∧
        (frameJ Bpre X rankOne U).app d₁ edge = forwardFrameSimplex X rankOne g ∧
        TopCat.toSSetObjEquiv W d₁
          (((rigidEvalNat R X rankOne).app U).app d₁ edge) =
          ContinuousMap.const _ (b x) := by
  intro β fa
  obtain ⟨hβ₀, hβ₁', hclock⟩ :=
    rf_principal_frame_source_unit_clock p E eP eS eE e₁ e₃ X H x f c
  have hβ₁ : β 1 = b x := hβ₁'.trans (bF_pNat H f)
  have hfa : bP _ _ fa = β 0 := (bP_postP Φ H hψ f.val).trans hβ₀.symm
  obtain ⟨T, hT, h0, _, _, τ, hb, hτ₀, hτeval⟩ :=
    realized_transport_frame_path ((R).X.sec 1 rankOne) H β fa hfa
  have hr : bP _ _ (τ 1) = b x := (hb 1).trans hβ₁
  refine ⟨hβ₀, hβ₁, hfa, T, hT, h0, τ, hr, hτ₀, hb, ?_, hτeval, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (congrArg (SSet.toTop.map i) (hb t)).trans (hclock t)
  · intro j z
    rw [rankOneF3_vertical_label_apply]
    apply congrArg (w j)
    exact Subtype.ext (hτeval j 1 z)
  · intro j fwd hstart a z
    rw [rankOneF3_vertical_label_apply]
    apply congrArg (w j)
    apply Subtype.ext
    let u := replacedFibreMap ψpre 1 rankOne (sing j) (b x) (fwd z)
    let u' := (eqToHom (congrArg (fiberTop (proj j)) hstart.symm)) u
    let v := transportEndpoint (proj j) β (T j) (hT j) u'
    change
      (WithGeneratedByTopology.equiv (τ 1)).1.1 (sing j) (ins (Y X) j z) =
        ((eqToHom (congrArg (fiberTop (proj j)) hβ₁)) v).val
    have hinput : u' = initialFrameMap β fa hfa j z := by
      apply Subtype.ext
      change ((eqToHom (congrArg (fiberTop (proj j)) hstart.symm)) u).val = _
      exact transport_fibre_cast_val p E eP eS eE e₁ e₃ j hstart.symm u
    exact (hτeval j 1 z).trans
      ((congrArg (fun k : Fib D (sing j) (β 0) ↦ T j (k, 1)) hinput.symm).trans
        (transport_fibre_cast_val p E eP eS eE e₁ e₃ j hβ₁ v).symm)
  · exact rf_principal_frame_reversed_correction p E eP eS eE e₁ e₃ X H x f (τ 1) hr w hw K
  · exact rf_principal_frame_marked_edge p E eP eS eE e₁ e₃ X H x f _

end StableAdams.SectionedFibrationClassification.CBar
