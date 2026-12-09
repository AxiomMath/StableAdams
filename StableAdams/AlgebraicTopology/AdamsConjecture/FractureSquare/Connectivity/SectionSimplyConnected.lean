module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsEquivariantObject
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiniteProduct
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGL
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- Realized sections preserve simple connectivity along the actual rigid-section zigzag. -/
theorem section_simplyConnected_iff {A B : RigSObj.{u}} (h : RigSObj.WeaklyEquivalent A B)
    (n : ℕ) (I : Vec n) (S : RS n) :
    SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec n I).obj S)) ↔
      SimplyConnectedSpace (SSet.toTop.obj ((B.X.sec n I).obj S)) := by
  induction h with
  | rel A B h =>
    obtain ⟨f, hf⟩ := h
    exact sc_iff_of_topWE (TopWE.of_weq _
      (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map
        ((show RigSHom A.X B.X from f).φ n I S) (hf n I S)))
  | refl A => rfl
  | symm A B h ih => exact ih.symm
  | trans A B C hAB hBC ihAB ihBC => exact ihAB.trans ihBC

set_option maxHeartbeats 4000000 in
/-- The actual localized GL section is simply connected at every positive grade. -/
private theorem plTop_section_simplyConnected_pos (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n)
    (hc : I ≠ zv (FinPt.of n)) (S : RS n) :
    SimplyConnectedSpace
      (SSet.toTop.obj (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec n I).obj S)) := by
  rw [componentwisePLocalization_sec]
  let Z := SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S)
  have : SimplyConnectedSpace Z := sc_topSec eT I hc S
  let K := TopCat.toSSet.obj Z
  have : SimplyConnectedSpace (SSet.toTop.obj K) := sc_sing Z
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  let x : K _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm z
  have h := pi01_of_sc K
  have : SimplyConnectedSpace (PUp p K) :=
    simplyConnected_PU p K x h.1 h.2 (fgπ_sing Z (fin_topSec eT I hc S) x)
  exact sc_sing (PUp p K)

set_option maxHeartbeats 4000000 in
/-- The actual localized GL sections are simply connected, including the zero grade. -/
theorem plTop_section_simplyConnected (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n) (S : RS n) :
    SimplyConnectedSpace
      (SSet.toTop.obj (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec n I).obj S)) := by
  by_cases hc : I = zv (FinPt.of n)
  · rw [componentwisePLocalization_sec]
    let K := ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S
    let v : K _⦋0⦌ :=
      ((show RigSHom _ _ from rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT eT).φ n I S).app _
        (AdamsLadder.topENVtx eT n I S)
    have : Subsingleton (SSet.toTop.obj K) := AFS.real_sub K (glDiskRigidSections_dsub_zero eT hc S) v
    let W := TopCat.toSSet.obj (SSet.toTop.obj K)
    let w : W _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex v)
    obtain ⟨hL, hv⟩ := pU_point p W (AFS.sing_sub (SSet.toTop.obj K)) w
    have : Subsingleton (SSet.toTop.obj ((pUFunctor p).obj W)) :=
      AFS.real_sub _ hL (hv _).some
    have : Nonempty (SSet.toTop.obj ((pUFunctor p).obj W)) :=
      ⟨StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (hv _).some⟩
    infer_instance
  · exact plTop_section_simplyConnected_pos p eT I hc S

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv
    (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR in
/-- The actual Adams-equivariant RF replacement has simply connected sections at every grade. -/
theorem tildeB_section_simplyConnected (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n) (S : RS n) :
    SimplyConnectedSpace
      (SSet.toTop.obj (((AdamsLadder.tildeB p E eP eS e₁ eE e₃).X.sec n I).obj S)) := by
  have hw := (AdamsLadder.adams_main_top p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT).2.2.2.2.1
  exact (section_simplyConnected_iff hw n I S).2 (plTop_section_simplyConnected p eT₃ I S)

end StableAdams.RankOneFiberDegree
