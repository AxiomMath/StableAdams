module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.TopologicalGL
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsEquivariantFiberType

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.PathModels

/-!
# Clause (1) for the actual `p`-local `GL^{top}` object

* `sc_iff_of_topWE`, `fh_iff_of_topWE`, `pU_topWE`, `fibType_of_topWE`: invariance under `TopWE`;
* **`plTop_fibType`**: at a positive grade, every homotopy fibre of the zero-section projection of
  `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` is weakly equivalent to `𝒫_p Sing ∏_t V_t` (`topGL_fibType` with
  `componentwisePLocalization_fibType_top`), under simple connectivity and finite integral homology of `|E_I^S|`, `|E_I^0|` and `∏_t V_t`.
-/

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop

/-- Simple connectivity is invariant under `TopWE`. -/
theorem sc_iff_of_topWE {A B : TopCat.{u}} (h : TopWE A B) : SimplyConnectedSpace A ↔ SimplyConnectedSpace B := by
  induction h with
  | rel A B hr =>
    obtain ⟨g, hg⟩ := hr
    exact ⟨fun _ => StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.simplyConnectedSpace_of_weq g hg,
      fun _ => sc_of_weq_rev g hg⟩
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Finite integral homology is invariant under `TopWE`. -/
theorem fh_iff_of_topWE {A B : TopCat.{u}} (h : TopWE A B) :
    (∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) A k)) ↔
      (∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) B k)) := by
  induction h with
  | rel A B hr =>
    obtain ⟨g, hg⟩ := hr
    refine ⟨fun hA k => Module.Finite.iff_addGroup_fg.2 ?_, fun hB => fh_of_weq (TopCat.ofHom g) hg hB⟩
    exact (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{u} ℤ) (TopCat.ofHom g)
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hg) k).1
      (Module.Finite.iff_addGroup_fg.1 (hA k))
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (p : ℕ) [Fact p.Prime]

/-- **`𝒫_p ∘ Sing` respects `TopWE`.** -/
theorem pU_topWE {A B : TopCat.{u}} (h : TopWE A B) :
    TopWE (PUp p (TopCat.toSSet.obj A)) (PUp p (TopCat.toSSet.obj B)) := by
  induction h with
  | rel A B hr =>
    obtain ⟨g, hg⟩ := hr
    exact TopWE.of_weq (A := PUp p _) (B := PUp p _) _ (StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pbU_map p _
      (StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map (TopCat.ofHom g)
        (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hg)))
  | refl A => exact TopWE.refl _
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The fibre type is invariant under `TopWE` of the model fibre. -/
theorem fibType_of_topWE {X : RigSObj.{u}} {n : ℕ} {J : Vec n} {S T : RS n} {r : S ⟶ T} {F F' : TopCat.{u}}
    (h : FibType X n J r F) (e : TopWE F F') : FibType X n J r F' := fun b => (h b).trans e

/-- The model fibre `∏_t V_t` of the actual `GL(𝒟)` object (universe one). -/
abbrev glFib {n : ℕ} (I : Vec n) (S : RS n) : TopCat.{1} :=
  TopCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.FibX n (Iv I) (Sv S)))

/-- **Clause (1) for the actual `p`-local `GL^{top}` object** `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))`: at a positive grade, if the
realized sections `|E_I^S|`, `|E_I^0|` and `∏_t V_t` are simply connected with finitely generated integral homology,
every homotopy fibre of the zero-section projection is weakly equivalent to `𝒫_p Sing ∏_t V_t`. -/
theorem plTop_fibType (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    {S : RS n} (h : (zeroRS n).carrier ⊆ S.carrier)
    [SimplyConnectedSpace (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S))]
    [SimplyConnectedSpace (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj (zeroRS n)))]
    [SimplyConnectedSpace (glFib I S)]
    (hHE : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S)) k))
    (hHB : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj (zeroRS n))) k))
    (hHF : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (glFib I S) k)) :
    FibType (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)) n I (retr h : S ⟶ zeroRS n)
      (PUp p (TopCat.toSSet.obj (glFib I S))) := by
  obtain ⟨y₀⟩ := (inferInstance :
    Nonempty (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj (zeroRS n))))
  have hF := StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop.topGL_fibType I eT hc h y₀
  have : SimplyConnectedSpace (fiber (endpointMap (realR (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) n I
      (retr h : S ⟶ zeroRS n))) y₀) := (sc_iff_of_topWE hF).2 inferInstance
  exact fibType_of_topWE (componentwisePLocalization_fibType_top p _ n I _ y₀ hHE hHB ((fh_iff_of_topWE hF).2 hHF)) (pU_topWE p hF)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop

noncomputable section

open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr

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
