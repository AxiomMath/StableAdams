module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.WeakEquivalenceIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.TopologicalGL
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.SerreFibration
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.GammaSpaceHomotopyTheory

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.SectionedFibrationClassification.RigidSubset

open StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

set_option autoImplicit false
noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

abbrev homotopyFibreHomology (R : Type u) [CommRing R] (k : ℕ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (b : Y) :=
  NH R k (TopCat.toSSet.obj (TopCat.of (fiber (endpointMap f) b)))

def homotopyFibreContinuation (R : Type u) [CommRing R] (k : ℕ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    [SimplyConnectedSpace Y] (b c : Y) :
    homotopyFibreHomology R k f b ≅ homotopyFibreHomology R k f c :=
  haveI : Fibration (TopCat.toSSet.map (TopCat.ofHom (endpointMap f))) :=
    isKanFibration_toSSet_map _ (isSerreFibration_endpointMap f)
  orientationContinuation R k (TopCat.ofHom (endpointMap f)) b c

def homotopyFibreSquareMap {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) (b : Y) :
    C(fiber (endpointMap f) b, fiber (endpointMap f') (c b)) :=
  fiberMapOver (mappingPathMap a c sq) c (endpointMap_mappingPathMap a c sq) b

theorem homotopyFibreSquareMap_weak {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) (ha : IsCubicalWeakEquivalence a)
    (hc : IsCubicalWeakEquivalence c) (b : Y) :
    IsCubicalWeakEquivalence (homotopyFibreSquareMap a c sq b) :=
  isCubicalWeakEquivalence_fiberMapOver (isSerreFibration_endpointMap f)
    (isSerreFibration_endpointMap f') _ c _ (weq_mappingPathMap a c sq ha) hc b

def homotopyFibreSquareHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) (ha : IsCubicalWeakEquivalence a)
    (hc : IsCubicalWeakEquivalence c) (b : Y) :
    homotopyFibreHomology R k f b ≅ homotopyFibreHomology R k f' (c b) :=
  weakSingularHomologyIso R k (TopCat.ofHom (homotopyFibreSquareMap a c sq b))
    (homotopyFibreSquareMap_weak a c sq ha hc b)

@[simp] theorem homotopyFibreSquareHomologyIso_hom (R : Type u) [CommRing R] (k : ℕ)
    {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} (a : C(X, X')) (c : C(Y, Y'))
    (sq : f'.comp a = c.comp f) (ha : IsCubicalWeakEquivalence a)
    (hc : IsCubicalWeakEquivalence c) (b : Y) :
    (homotopyFibreSquareHomologyIso R k a c sq ha hc b).hom =
      nH R k (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreSquareMap a c sq b))) := rfl

variable (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {n : ℕ} (I : Vec n)
  (hc : I ≠ zv (FinPt.of n)) (S : RS n) (h : (zeroRS n).carrier ⊆ S.carrier)

abbrev topGLMayProjection := (SSet.toTop.map (mayLowerU I S (zeroRS n))).hom
abbrev topGLMayToRigid (T : RS n) := (SSet.toTop.map (mayCmpU I T)).hom
abbrev topGLRigidProjection := (SSet.toTop.map
  (SSet.uliftFunctor.{1, 0}.map (StableAdams.ConnectiveComplexKTheory.rigidRetrGL (I := Iv I) (Sv S) (Sv (zeroRS n))))).hom
abbrev topGLMayToGU (T : RS n) := (SSet.toTop.map (glMayToGU T hc)).hom

theorem topGLMayToRigid_weak (T : RS n) : IsCubicalWeakEquivalence (topGLMayToRigid I T) :=
  weq_real _ (weq_glMayU_rigidGL I T)

theorem topGLMayToGU_weak (T : RS n) : IsCubicalWeakEquivalence (topGLMayToGU I hc T) :=
  weq_real _ (weq_glMayToGU T hc)

end StableAdams.RankOneFiberDegree
