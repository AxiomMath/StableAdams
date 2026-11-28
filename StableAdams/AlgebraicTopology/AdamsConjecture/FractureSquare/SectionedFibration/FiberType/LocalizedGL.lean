module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGLOfSimplyConnected
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.Product
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.FiniteCW
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FractureHypotheses
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Product
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.HomologyFinitelyGenerated
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.PathModels

/-!
# Clause (1) for the p-local `GL^{top}` object, with every fibre input discharged

* `sc_glFib` (`sc_FibX`), `sc_topSec` (`sc_topGL_pos`), `fin_topSec` (through
  `fin_glMayU_final` and `fin_topGL`): the simple connectivity / finite-homology inputs of
  `plTop_fibType` on the `GL^{top}` sections at a positive grade;
* `sc_pi'`, `fh_sphU` (`fgm_sphSet` through `finite_singH_ulift_iff`), `sc_sphU`, `fh_pi`
  (`fg_prod`, induction over `Fin k`), **`fh_glFib`**: `∏_t V_t` has finitely generated integral homology;
* **`plTop_fibType_final`**: clause (1) for `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` at every positive grade, no remaining input.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop

/-- **`∏_t V_t` is simply connected** (`sc_FibX`, lifted to universe one). -/
theorem sc_glFib {n : ℕ} (I : Vec n) (S : RS n) : SimplyConnectedSpace (glFib I S) :=
  haveI := StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.sc_FibX n (Iv I) (Sv S)
  StableAdams.ArithmeticFractureSquare.DiskSphere.BarSC.sc_of_homeomorph Homeomorph.ulift

/-- **Simple connectivity of the `GL^{top}` sections** at a positive grade (`sc_topGL_pos`). -/
theorem sc_topSec (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    (S : RS n) : SimplyConnectedSpace (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S)) :=
  StableAdams.ArithmeticFractureSquare.DiskSphere.sc_topGL_pos I S hc

/-- **Finite integral homology of the `GL^{top}` sections** at a positive grade (`fin_glMayU_final`, transferred by `fin_topGL`). -/
theorem fin_topSec (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    (S : RS n) (k : ℕ) : Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S)) k) :=
  fin_topGL S hc (StableAdams.ArithmeticFractureSquare.DiskSphere.fin_glMayU_final I S) k

/-- Finite products of simply connected spaces are simply connected (universe-polymorphic). -/
theorem sc_pi' {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] [∀ i, SimplyConnectedSpace (Z i)] :
    SimplyConnectedSpace (∀ i, Z i) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  congr 1
  funext i
  exact Subsingleton.elim _ _

/-- **A sphere factor `V = sphSet i b` has finitely generated integral homology** (universe one;
`fgm_sphSet` through the universe/coefficient bridge `finite_singH_ulift_iff`). -/
theorem fh_sphU (i : ℕ) (b : Bool) (q : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of (ULift.{1} (StableAdams.ConnectiveComplexKTheory.sphSet i b))) q) := by
  let K := TopCat.toSSet.obj (TopCat.of (StableAdams.ConnectiveComplexKTheory.sphSet i b))
  have h1 : ∀ q, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj K))) q) := fun q =>
    (StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.finite_singH_ulift_iff K q).2 (StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.fgm_sphSet i b q)
  let g : C(SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj K), ULift.{1} (StableAdams.ConnectiveComplexKTheory.sphSet i b)) :=
    (⟨(Homeomorph.ulift.{1, 0} (X := StableAdams.ConnectiveComplexKTheory.sphSet i b)).symm,
      (Homeomorph.ulift.{1, 0} (X := StableAdams.ConnectiveComplexKTheory.sphSet i b)).symm.continuous⟩ :
        C(StableAdams.ConnectiveComplexKTheory.sphSet i b, ULift.{1} (StableAdams.ConnectiveComplexKTheory.sphSet i b))).comp
      ((sSetTopAdj.counit.app (TopCat.of (StableAdams.ConnectiveComplexKTheory.sphSet i b))).hom.comp
        (⟨StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.hU K, (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.hU K).continuous⟩ :
          C(SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj K), SSet.toTop.obj K)))
  have hg : IsCubicalWeakEquivalence g :=
    (isCubicalWeakEquivalence_homeomorph _).comp
      ((StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit _).comp
        (isCubicalWeakEquivalence_homeomorph _))
  exact (fh_iff_of_topWE (TopWE.of_weq (A := TopCat.of _) (B := TopCat.of _) g hg)).1 h1 q

theorem sc_sphU (i : ℕ) (b : Bool) : SimplyConnectedSpace (ULift.{1} (StableAdams.ConnectiveComplexKTheory.sphSet i b)) :=
  haveI := StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.sc_sphSet i b
  StableAdams.ArithmeticFractureSquare.DiskSphere.BarSC.sc_of_homeomorph Homeomorph.ulift

/-- **Finite products** of simply connected spaces of finite integral homology have finite integral homology
(`fg_prod`, the empty product included). -/
theorem fh_pi : ∀ (k : ℕ) (W : Fin k → Type 1) [∀ i, TopologicalSpace (W i)] [∀ i, SimplyConnectedSpace (W i)],
    (∀ i q, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of (W i)) q)) →
    ∀ q, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of (∀ i, W i)) q) := by
  intro k
  induction k with
  | zero =>
    intro W _ _ _ q
    have : Unique (∀ i : Fin 0, W i) := Pi.uniqueOfIsEmpty _
    have : Unique (ULift.{1} (StableAdams.ConnectiveComplexKTheory.sphSet 0 false)) :=
      ⟨⟨⟨⟨StableAdams.ConnectiveComplexKTheory.sphBase 0, rfl⟩⟩⟩, fun a => by
        have : Subsingleton (StableAdams.ConnectiveComplexKTheory.sphSet 0 false) := Set.subsingleton_singleton.coe_sort
        exact ULift.ext (Subsingleton.elim _ _)⟩
    exact (fh_iff_of_topWE (TopWE.of_homeo (A := TopCat.of (∀ i : Fin 0, W i))
      (B := TopCat.of (ULift.{1} (StableAdams.ConnectiveComplexKTheory.sphSet 0 false))) (Homeomorph.homeomorphOfUnique _ _))).2
      (fh_sphU 0 false) q
  | succ k ih =>
    intro W _ _ hW q
    haveI : SimplyConnectedSpace (∀ i : Fin k, W i.succ) := sc_pi'
    have hY := ih (fun i => W i.succ) (fun i => hW i.succ)
    have hP : ∀ q, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
        (TopCat.of (W 0 × ∀ i : Fin k, W i.succ)) q) := fun q =>
      Module.Finite.iff_addGroup_fg.2 (StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.fg_prod
        (fun a => Module.Finite.iff_addGroup_fg.1 (hW 0 a)) (fun a => Module.Finite.iff_addGroup_fg.1 (hY a)) q)
    exact (fh_iff_of_topWE (TopWE.of_homeo (A := TopCat.of (∀ i, W i))
      (B := TopCat.of (W 0 × ∀ i : Fin k, W i.succ)) (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.FinCWModel.piFinSuccHomeo W))).2 hP q

/-- **`∏_t V_t` has finitely generated integral homology.** -/
theorem fh_glFib {n : ℕ} (I : Vec n) (S : RS n) (q : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (glFib I S) q) := by
  haveI : ∀ t, SimplyConnectedSpace (ULift.{1} (StableAdams.ConnectiveComplexKTheory.sphSet (Iv I t) (decide (t ∈ Sv S)))) :=
    fun t => sc_sphU _ _
  haveI : ∀ t, SimplyConnectedSpace (ULift.{1} ((rigidFam n (Iv I) (Sv S)).X t)) := fun t => sc_sphU _ _
  exact (fh_iff_of_topWE (TopWE.of_homeo (A := glFib I S) (B := TopCat.of (∀ t, ULift.{1} ((rigidFam n (Iv I) (Sv S)).X t)))
    (Homeomorph.ulift.trans (Homeomorph.piCongrRight fun _ => Homeomorph.ulift.symm)))).2 (fun q => fh_pi n _ (fun t q => fh_sphU _ _ q) q) q

variable (p : ℕ) [Fact p.Prime]

/-- **Clause (1) for the actual `p`-local `GL^{top}` object, with every input discharged**: at a positive grade,
every homotopy fibre of the zero-section projection of `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` is weakly equivalent to
`𝒫_p Sing ∏_t V_t`. -/
theorem plTop_fibType_final (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n)
    (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) {S : RS n} (h : (zeroRS n).carrier ⊆ S.carrier) :
    FibType (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)) n I (retr h : S ⟶ zeroRS n)
      (PUp p (TopCat.toSSet.obj (glFib I S))) :=
  haveI := sc_topSec eT I hc S
  haveI := sc_topSec eT I hc (zeroRS n)
  haveI := sc_glFib I S
  plTop_fibType p eT I hc h (fin_topSec eT I hc S) (fin_topSec eT I hc (zeroRS n)) (fh_glFib I S)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN) (hαG : AlphaWeak p _ goodFactors_DGL)
  (hpq : p ≠ q)

  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
