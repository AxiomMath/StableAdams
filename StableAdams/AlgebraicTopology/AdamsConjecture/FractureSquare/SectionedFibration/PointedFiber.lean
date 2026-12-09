module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGL
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberModelInvariance
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.PointedFiberTransport
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.SectionedFibrationInvariance

set_option backward.isDefEq.respectTransparency false

noncomputable section
set_option quotPrecheck false
universe u

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

private theorem marked_of_joined {T : TopCat.{u}} {a b : T} (h : Joined a b) :
    PointedWeaklyEquivalent ⟨T, a⟩ ⟨T, b⟩ := by
  obtain ⟨γ⟩ := h
  let f : C(T, T) := ContinuousMap.id T
  let m : mappingPath f := ⟨(a, γ.toContinuousMap), γ.source⟩
  have hw : IsCubicalWeakEquivalence (endpointMap f) := by
    refine cweak_of_homotopic ?_ (isCubicalWeakEquivalence_mappingPathPr f)
    exact ⟨{ toFun := fun z ↦ z.2.val.2 z.1
             continuous_toFun := by fun_prop
             map_zero_left := fun z ↦ z.property
             map_one_left := fun _ ↦ rfl }⟩
  exact .trans _ ⟨mappingPath f, m⟩ _
    (.symm _ _ (pointed_of_weak (mappingPathPr f) rfl (isCubicalWeakEquivalence_mappingPathPr f)))
    (pointed_of_weak (endpointMap f) γ.target hw)

theorem original_marked_of_topWE {A B : TopCat.{u}} (h : TopWE A B) :
    SimplyConnectedSpace B → ∀ (a : A) (b : B), PointedWeaklyEquivalent ⟨A, a⟩ ⟨B, b⟩ := by
  induction h with
  | rel A B h =>
    obtain ⟨g, hg⟩ := h
    intro hB a b
    letI : SimplyConnectedSpace B := hB
    exact .trans _ ⟨B, g a⟩ _ (pointed_of_weak g rfl hg)
      (marked_of_joined (PathConnectedSpace.joined (g a) b))
  | refl A =>
    intro hA a b
    letI : SimplyConnectedSpace A := hA
    exact marked_of_joined (PathConnectedSpace.joined a b)
  | symm A B h ih =>
    intro hA b a
    exact .symm _ _ (ih ((sc_iff_of_topWE h).1 hA) a b)
  | trans A B C hAB hBC ihAB ihBC =>
    intro hC a c
    letI : SimplyConnectedSpace B := (sc_iff_of_topWE hBC).2 hC
    let b : B := Classical.choice (inferInstance : Nonempty B)
    exact .trans _ _ _ (ihAB inferInstance a b) (ihBC hC b c)

private theorem forget_marked {A B : PSpace.{u}} (h : PointedWeaklyEquivalent A B) :
    TopWE (TopCat.of A.X) (TopCat.of B.X) := by
  induction h with
  | rel A B hr =>
    obtain ⟨f, _, hf⟩ := hr
    exact TopWE.of_weq f hf
  | refl A => exact TopWE.refl _
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Rigid

variable (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : Rig n)

local notation "D" => A.X.sec n I ⋙ SSet.toTop

private abbrev markedHofib (b : Bse D) : PSpace.{u} :=
  ⟨fiber (endpointMap (pr D S)) b,
    ⟨mappingPathConst (pr D S) (sec D S b), pr_sec D S b⟩⟩

theorem original_strict_to_markedHofib (b : Bse D)
    (hp : SSet.modelCategoryQuillen.J.rlp (rretr A.X I S)) :
    PointedWeaklyEquivalent ⟨Fib D S b, secF D S b⟩ (markedHofib A n I S b) := by
  let g := cmp₀ (fiberIncl (pr D S) b) (pr D S) b (fun z ↦ z.property)
  exact pointed_of_weak g rfl
    (weq_cmp_strict (pr D S) (realized_kan_serre _ hp) b b rfl (fun z ↦ z.property))

end Rigid

section Literal

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R₁" => Constr.RF.obj Bpre
local notation "L" => componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)

variable (hLadder : RigSObj.WeaklyEquivalent (AFS.afsObj (kapAn p E eP eS eE e₁ e₃))
    (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)))

private abbrev glSing {n : ℕ} (I : Vec n) (S : Rig n) := TopCat.toSSet.obj (glFib I S)

private def glSingVertex {n : ℕ} (I : Vec n) (S : Rig n) : glSing I S _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (ULift.up (bpt n (Iv I) (Sv S)))

private theorem glPU_simplyConnected {n : ℕ} (I : Vec n) (S : Rig n) :
    SimplyConnectedSpace (PUp p (glSing I S)) := by
  haveI := sc_glFib I S
  haveI := sc_sing (glFib I S)
  have h := pi01_of_sc (glSing I S)
  exact simplyConnected_PU p (glSing I S) (glSingVertex I S) h.1 h.2
    (fgπ_sing (glFib I S) (fh_glFib I S) (glSingVertex I S))

include hLadder in
private theorem original_literal_rf_hofib_type {n : ℕ} (I : Vec n)
    (hI : I ≠ zv (FinPt.of n)) (S : Rig n) :
    FibType R₁ n I (retr0 S) (PUp p (glSing I S)) := by
  have hW : RigSObj.WeaklyEquivalent R₁ L :=
    .trans _ _ _ (.symm _ _ (.rel _ _ ⟨Constr.ηR.app Bpre, Constr.isEquiv_ηR Bpre⟩)) hLadder
  exact (fibType_transfer hW n I (retr0 S) _).2
    (plTop_fibType_final p eT₃ I hI (zeroRS_le n S))

include hLadder in
/-- The literal RF section marking and the geometric unit point in its archived model. -/
theorem original_literal_rf_marked_glPU {n : ℕ} (I : Vec n)
    (hI : I ≠ zv (FinPt.of n)) (S : Rig n) (b : Bse ((R₁).X.sec n I ⋙ SSet.toTop)) :
    PointedWeaklyEquivalent
      ⟨Fib ((R₁).X.sec n I ⋙ SSet.toTop) S b, secF ((R₁).X.sec n I ⋙ SSet.toTop) S b⟩
      ⟨PUp p (glSing I S),
        (thetaPU p (glSing I S)).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (glSingVertex I S))⟩ :=
  .trans _ (markedHofib R₁ n I S b) _
    (original_strict_to_markedHofib R₁ n I S b (RF_projection_kan Bpre n I S))
    (original_marked_of_topWE
      (original_literal_rf_hofib_type p E eP eS eE e₁ e₃ eT₃ hLadder I hI S b)
      (glPU_simplyConnected p I S) _ _)

end Literal

end StableAdams.SectionedFibrationClassification.CBar
