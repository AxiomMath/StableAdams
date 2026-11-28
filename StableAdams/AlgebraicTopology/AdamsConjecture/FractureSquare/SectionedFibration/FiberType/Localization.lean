module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.FinitelyGeneratedHomology
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTypeSquare
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiberSequence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.SingularMapFiber
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.PathModels
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

/-!
# Clause (1) for the componentwise `p`-localization, from the topological fibre

* generic: weak equivalences reflect path connectedness and simple connectivity (`sc_of_weq_rev`); `π₀`, `π₁` of a
  Kan complex with simply connected realization vanish (`pi01_of_sc`); finitely generated `π_*` of `Sing X`
  (`fgπ_sing`, through Serre finiteness); the strict fibre of a Serre fibration is its homotopy
  fibre (`weq_cmp_strict`);
* **`componentwisePLocalization_fibType_top`**: if `|E_I^S|`, `|E_I^T|` and `hofib_{y₀}|r|` are simply connected with finitely generated
  integral homology, every homotopy fibre of `π_I^S` for `componentwisePLocalization p A` is weakly equivalent to
  `𝒫_p Sing hofib_{y₀}|r|`: the fibre datum is the strict fibre of the mapping-path fibration
  `|E_I^S| ≃ M_{|r|} → |E_I^T|` (`pU_fiber_const`), and `𝒫_p` of the weak equivalence `|E_I^S| → M_{|r|}`
  transports the fibres.
-/

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop

/-- Path connectedness pulls back along a weak equivalence. -/
theorem pathConnected_of_weq {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [PathConnectedSpace B]
    (g : C(A, B)) (hg : IsCubicalWeakEquivalence g) : PathConnectedSpace A := by
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨a₀, -⟩ := hg.1 b₀
  exact ⟨⟨a₀⟩, fun a a' => hg.2.1 a a' (PathConnectedSpace.joined (g a) (g a'))⟩

/-- Simple connectivity pulls back along a weak equivalence. -/
theorem sc_of_weq_rev {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [SimplyConnectedSpace B]
    (g : C(A, B)) (hg : IsCubicalWeakEquivalence g) : SimplyConnectedSpace A := by
  have hpc := pathConnected_of_weq g hg
  obtain ⟨a₀⟩ := hpc.nonempty
  have h1 : Subsingleton (HomotopyGroup (Fin 1) B (g a₀)) :=
    StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected (g a₀)
  have h2 : Subsingleton (HomotopyGroup (Fin 1) A a₀) := (hg.2.2 1 a₀).1.subsingleton
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun a =>
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined a₀ a) 1 h2

/-- `π₀` and `π₁` of a Kan complex with simply connected realization are trivial. -/
theorem pi01_of_sc (K : SSet.{u}) [SSet.KanComplex K] [SimplyConnectedSpace (SSet.toTop.obj K)] :
    Subsingleton K.π₀ ∧ ∀ y, Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π K 1 y) := by
  refine ⟨?_, fun y => ?_⟩
  · have : Subsingleton (ZerothHomotopy (SSet.toTop.obj K)) :=
      (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
    exact (StableAdams.GammaSpaceHomotopyTheory.piZeroRealizationEquiv K).symm.injective.subsingleton
  · have : Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj K) (realPt K y)) :=
      StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    exact (realPiMulEquiv K y 0).injective.subsingleton

/-- The singular complex of a simply connected space has simply connected realization. -/
theorem sc_sing (X : TopCat.{u}) [SimplyConnectedSpace X] : SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj X)) :=
  @sc_of_weq_rev _ X _ _ ‹_› (sSetTopAdj.counit.app X).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit X)

/-- Finite integral homology transfers along a weak equivalence. -/
theorem fh_of_weq {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsCubicalWeakEquivalence f.hom)
    (hY : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) Y k)) (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) X k) :=
  Module.Finite.iff_addGroup_fg.2 ((StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{u} ℤ) f
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hf) k).2
    (Module.Finite.iff_addGroup_fg.1 (hY k)))

/-- `π_*` of the singular complex of a simply connected space of finite integral homology is finitely generated. -/
theorem fgπ_sing (X : TopCat.{u}) [SimplyConnectedSpace X]
    (hX : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) X k)) (x : (TopCat.toSSet.obj X) _⦋0⦌) :
    ∀ i, FGπ (TopCat.toSSet.obj X) x i := by
  have := sc_sing X
  have h := pi01_of_sc (TopCat.toSSet.obj X)
  exact fgπ_of_homology _ x h.1 h.2 (fh_of_weq (TopCat.ofHom (sSetTopAdj.counit.app X).hom)
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit X) hX)

/-- **The strict fibre of a Serre fibration is its homotopy fibre**, in the `cmp₀` form. -/
theorem weq_cmp_strict {M Y : Type u} [TopologicalSpace M] [TopologicalSpace Y] (q : C(M, Y))
    (hq : IsSerreFibration q) (y₀ y₁ : Y) (h : y₁ = y₀)
    (hpj : ∀ z : fiber q y₀, q (fiberIncl q y₀ z) = y₁) :
    IsCubicalWeakEquivalence (cmp₀ (fiberIncl q y₀) q y₁ hpj) := by
  subst h
  have e : cmp₀ (fiberIncl q y₁) q y₁ hpj =
      fiberMapOver (mappingPathConst q) (ContinuousMap.id Y) rfl y₁ := rfl
  rw [e]
  exact isCubicalWeakEquivalence_fiberMapOver hq (isSerreFibration_endpointMap q) _ _ rfl
    (isCubicalWeakEquivalence_mappingPathConst q) (isCubicalWeakEquivalence_id Y) y₁

/-- The counit at the vertex of a point (universe-polymorphic). -/
theorem counit_vertex' (T : TopCat.{u}) (a : T) :
    (sSetTopAdj.counit.app T).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (TopCat.toSSetObj₀Equiv.symm a)) = a := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.right_triangle_components T) (Opposite.op ⦋0⦌)) (TopCat.toSSetObj₀Equiv.symm a)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
  have h2 : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map (sSetTopAdj.counit.app T)).app (Opposite.op ⦋0⦌)
      ((sSetTopAdj.unit.app (TopCat.toSSet.obj T)).app (Opposite.op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a))) = a := by
    rw [h]
    exact Equiv.apply_symm_apply _ _
  unfold StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex
  refine Eq.trans ?_ h2
  rfl

variable (p : ℕ) [Fact p.Prime] (A : RigSObj.{u}) (n : ℕ) (I : Vec n)

/-- **Clause (1) for the componentwise `p`-localization, from the topological fibre**: if the realized sections
`|E_I^S|`, `|E_I^T|` and the homotopy fibre `hofib_{y₀}(|r|)` are simply connected with finitely generated integral
homology, then every homotopy fibre of `π_I^S` for `componentwisePLocalization p A` is weakly equivalent to `𝒫_p Sing hofib_{y₀}(|r|)`.
(The fibre datum is the strict fibre of the mapping-path fibration `|E_I^S| ≃ M_{|r|} → |E_I^T|`.) -/
theorem componentwisePLocalization_fibType_top {S T : RS n} (r : S ⟶ T) (y₀ : SSet.toTop.obj ((A.X.sec n I).obj T))
    [SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec n I).obj S))]
    [SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec n I).obj T))]
    [SimplyConnectedSpace (fiber (endpointMap (realR A n I r)) y₀)]
    (hHE : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (SSet.toTop.obj ((A.X.sec n I).obj S)) k))
    (hHB : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (SSet.toTop.obj ((A.X.sec n I).obj T)) k))
    (hHF : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ)
      (TopCat.of (fiber (endpointMap (realR A n I r)) y₀)) k)) :
    FibType (componentwisePLocalization p A) n I r
      (PUp p (TopCat.toSSet.obj (TopCat.of (fiber (endpointMap (realR A n I r)) y₀)))) := by
  let YS := SSet.toTop.obj ((A.X.sec n I).obj S)
  let YT := SSet.toTop.obj ((A.X.sec n I).obj T)
  let g := realR A n I r
  let M : TopCat.{u} := TopCat.of (mappingPath g)
  let Fq : TopCat.{u} := TopCat.of (fiber (endpointMap g) y₀)
  let iM : YS ⟶ M := TopCat.ofHom (mappingPathConst g)
  let qM : M ⟶ YT := TopCat.ofHom (endpointMap g)
  let inc : Fq ⟶ M := TopCat.ofHom (fiberIncl (endpointMap g) y₀)
  have hqi : iM ≫ qM = SSet.toTop.map ((A.X.sec n I).map r) := rfl
  let jK := TopCat.toSSet.map inc
  let pK := TopCat.toSSet.map qM
  let xB : (TopCat.toSSet.obj YT) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm y₀
  have hc : jK ≫ pK = SSet.const xB := by
    rw [← Functor.map_comp]
    have : inc ≫ qM = TopCat.ofHom (ContinuousMap.const Fq y₀) :=
      TopCat.hom_ext (ContinuousMap.ext fun z => z.2)
    rw [this]
    ext k σ
    rfl
  obtain ⟨f₀⟩ := (inferInstance : Nonempty (fiber (endpointMap g) y₀))
  let xF : (TopCat.toSSet.obj Fq) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm f₀
  haveI : SimplyConnectedSpace (mappingPath g) :=
    sc_of_weq_rev (mappingPathPr g) (isCubicalWeakEquivalence_mappingPathPr g)
  have hHM : ∀ k, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) M k) :=
    fh_of_weq (X := M) (Y := YS) (TopCat.ofHom (mappingPathPr g)) (isCubicalWeakEquivalence_mappingPathPr g) hHE
  haveI := sc_sing Fq
  haveI := sc_sing M
  haveI := sc_sing YT
  have hF := pi01_of_sc (TopCat.toSSet.obj Fq)
  have hE := pi01_of_sc (TopCat.toSSet.obj M)
  have hB := pi01_of_sc (TopCat.toSSet.obj YT)
  have hb : (sSetTopAdj.counit.app YT).hom (realPt _ xB) = y₀ := by
    rw [realPt_eq_unit]
    exact counit_vertex' YT y₀
  have hz := (zero_of_const p jK pK xB hc).1
  have hfib : IsCubicalWeakEquivalence (cmp₀ (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom (realPt _ xB) hz) := by
    have hj : (sSetTopAdj.counit.app M).hom.comp (SSet.toTop.map jK).hom =
        inc.hom.comp (sSetTopAdj.counit.app Fq).hom :=
      congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality inc)
    have hp : qM.hom.comp (sSetTopAdj.counit.app M).hom =
        (sSetTopAdj.counit.app YT).hom.comp (SSet.toTop.map pK).hom :=
      (congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality qM)).symm
    have hpj' : ∀ z, qM.hom (inc.hom z) = (sSetTopAdj.counit.app YT).hom (realPt _ xB) :=
      fun z => z.2.trans hb.symm
    have hsq := cmp_square (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom inc.hom qM.hom
      (sSetTopAdj.counit.app Fq).hom (sSetTopAdj.counit.app M).hom (sSetTopAdj.counit.app YT).hom
      (realPt _ xB) hz hpj' hj hp
    have hw' : IsCubicalWeakEquivalence (cmp' inc.hom qM.hom (sSetTopAdj.counit.app YT).hom (realPt _ xB) hpj') :=
      weq_cmp_strict qM.hom (isSerreFibration_endpointMap g) y₀ _ hb hpj'
    have hu : IsCubicalWeakEquivalence (uFib (SSet.toTop.map pK).hom qM.hom (sSetTopAdj.counit.app M).hom
        (sSetTopAdj.counit.app YT).hom (realPt _ xB) hp) :=
      isCubicalWeakEquivalence_fiberMapOver (isSerreFibration_endpointMap _) (isSerreFibration_endpointMap _) _ _ _
        (weq_mappingPathMap _ _ hp (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit M))
        (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit YT) _
    refine hu.of_comp ?_
    rw [← hsq]
    exact hw'.comp (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit Fq)
  have hw := pU_fiber_const p jK pK xF xB hc hF.1 hF.2 (fgπ_sing Fq hHF xF) hE.1 hE.2 (fgπ_sing M hHM _)
    hB.1 hB.2 (fgπ_sing YT hHB xB) hfib
  have := simplyConnected_PU p (TopCat.toSSet.obj YT) xB hB.1 hB.2 (fgπ_sing YT hHB xB)
  have hSR : SR.map ((A.X.sec n I).map r) = TopCat.toSSet.map iM ≫ pK := by
    show TopCat.toSSet.map (SSet.toTop.map _) = _
    rw [← hqi, Functor.map_comp]
  have hsq2 : (PUMap p pK).hom.comp (PUMap p (TopCat.toSSet.map iM)).hom =
      (ContinuousMap.id _).comp (PUMap p (SR.map ((A.X.sec n I).map r))).hom := by
    rw [hSR, PUMap_comp]
    rfl
  have hiM : IsCubicalWeakEquivalence (PUMap p (TopCat.toSSet.map iM)).hom :=
    weq_pbU_map p _ (isWeakEquivalence_toSSet_map iM
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
        (isCubicalWeakEquivalence_mappingPathConst g)))
  have key := (fibAll_iff_of_square _ _ _ _ hsq2 hiM (isCubicalWeakEquivalence_id _)
    (PUp p (TopCat.toSSet.obj Fq))).2 fun b' =>
      (topWE_fiber_of_joined _ (PathConnectedSpace.joined b' ((thetaPU p _).hom (realPt _ xB)))).trans
        (TopWE.of_weq (A := PUp p (TopCat.toSSet.obj Fq)) (B := TopCat.of _) _ hw).symm
  intro b
  exact (topWE_fiber_sing (PUMap p (SR.map ((A.X.sec n I).map r))) b).trans (key _)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
