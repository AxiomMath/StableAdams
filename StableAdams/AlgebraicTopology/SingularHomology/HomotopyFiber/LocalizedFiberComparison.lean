module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiberSequence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.BKCompleteness
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.ModP

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime] {E B : TopCat.{u}} (q : E ⟶ B) (b : B)

abbrev strictFibreInclusion : fiberTop q b ⟶ E := TopCat.ofHom (fiberIncl q.hom b)
abbrev strictFibreSingularInclusion :
    TopCat.toSSet.obj (fiberTop q b) ⟶ TopCat.toSSet.obj E :=
  TopCat.toSSet.map (strictFibreInclusion q b)
abbrev strictFibreSingularBase : (TopCat.toSSet.obj B) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm b

theorem strictFibreSingular_zero :
    strictFibreSingularInclusion q b ≫ TopCat.toSSet.map q = SSet.const (strictFibreSingularBase b) := by
  rw [← Functor.map_comp]
  have h : strictFibreInclusion q b ≫ q =
      TopCat.ofHom (ContinuousMap.const (fiberTop q b) b) :=
    TopCat.hom_ext (ContinuousMap.ext fun z => z.2)
  rw [h]
  ext k σ
  rfl

abbrev singularStrictFibreComparison :=
  cmp₀ (SSet.toTop.map (strictFibreSingularInclusion q b)).hom
    (SSet.toTop.map (TopCat.toSSet.map q)).hom (realPt _ (strictFibreSingularBase b))
    (zero_of_const p _ _ _ (strictFibreSingular_zero q b)).1

def localizedStrictFibreComparison :
    C(PUp p (TopCat.toSSet.obj (fiberTop q b)),
      fiber (endpointMap (PUMap p (TopCat.toSSet.map q)).hom)
        ((thetaPU p (TopCat.toSSet.obj B)).hom (realPt _ (strictFibreSingularBase b)))) :=
  cmp' (PUMap p (strictFibreSingularInclusion q b)).hom (PUMap p (TopCat.toSSet.map q)).hom
    (thetaPU p (TopCat.toSSet.obj B)).hom (realPt _ (strictFibreSingularBase b))
    (zero_of_const p _ _ _ (strictFibreSingular_zero q b)).2

theorem singularStrictFibreComparison_weak (hq : IsSerreFibration q.hom) :
    IsCubicalWeakEquivalence (singularStrictFibreComparison p q b) := by
  let Fq := fiberTop q b
  let inc : Fq ⟶ E := TopCat.ofHom (fiberIncl q.hom b)
  let jK := strictFibreSingularInclusion q b
  let pK := TopCat.toSSet.map q
  let xB := strictFibreSingularBase b
  have hb : (sSetTopAdj.counit.app B).hom (realPt _ xB) = b := by
    rw [realPt_eq_unit]
    exact counit_vertex' B b
  have hj : (sSetTopAdj.counit.app E).hom.comp (SSet.toTop.map jK).hom =
      inc.hom.comp (sSetTopAdj.counit.app Fq).hom :=
    congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality inc)
  have hp : q.hom.comp (sSetTopAdj.counit.app E).hom =
      (sSetTopAdj.counit.app B).hom.comp (SSet.toTop.map pK).hom :=
    (congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality q)).symm
  have hpj : ∀ z, q.hom (inc.hom z) = (sSetTopAdj.counit.app B).hom (realPt _ xB) :=
    fun z => z.2.trans hb.symm
  have hs := cmp_square (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom inc.hom q.hom
    (sSetTopAdj.counit.app Fq).hom (sSetTopAdj.counit.app E).hom (sSetTopAdj.counit.app B).hom
    (realPt _ xB) (zero_of_const p jK pK xB (strictFibreSingular_zero q b)).1 hpj hj hp
  have hw : IsCubicalWeakEquivalence
      (cmp' inc.hom q.hom (sSetTopAdj.counit.app B).hom (realPt _ xB) hpj) :=
    weq_cmp_strict q.hom hq b _ hb hpj
  have hu : IsCubicalWeakEquivalence (uFib (SSet.toTop.map pK).hom q.hom
      (sSetTopAdj.counit.app E).hom (sSetTopAdj.counit.app B).hom (realPt _ xB) hp) :=
    isCubicalWeakEquivalence_fiberMapOver (isSerreFibration_endpointMap _)
      (isSerreFibration_endpointMap _) _ _ _
      (weq_mappingPathMap _ _ hp (SingularCounitTriad.isCubicalWeakEquivalence_counit E))
      (SingularCounitTriad.isCubicalWeakEquivalence_counit B) _
  refine hu.of_comp ?_
  rw [← hs]
  exact hw.comp (SingularCounitTriad.isCubicalWeakEquivalence_counit Fq)

theorem localizedStrictFibreComparison_weak (hq : IsSerreFibration q.hom)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B] [SimplyConnectedSpace (fiberTop q b)]
    (hHF : ∀ k, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (fiberTop q b) k))
    (hHE : ∀ k, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) E k))
    (hHB : ∀ k, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) B k)) :
    IsCubicalWeakEquivalence (localizedStrictFibreComparison p q b) := by
  let Fq := fiberTop q b
  let jK := strictFibreSingularInclusion q b
  let pK := TopCat.toSSet.map q
  let xB := strictFibreSingularBase b
  obtain ⟨f₀⟩ := (inferInstance : Nonempty Fq)
  let xF : (TopCat.toSSet.obj Fq) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm f₀
  let := sc_sing Fq
  let := sc_sing E
  let := sc_sing B
  have hF := pi01_of_sc (TopCat.toSSet.obj Fq)
  have hE := pi01_of_sc (TopCat.toSSet.obj E)
  have hB := pi01_of_sc (TopCat.toSSet.obj B)
  exact pU_fiber_const p jK pK xF xB (strictFibreSingular_zero q b)
    hF.1 hF.2 (fgπ_sing Fq hHF xF) hE.1 hE.2 (fgπ_sing E hHE _)
    hB.1 hB.2 (fgπ_sing B hHB xB) (singularStrictFibreComparison_weak p q b hq)

end StableAdams.RankOneFiberDegree
