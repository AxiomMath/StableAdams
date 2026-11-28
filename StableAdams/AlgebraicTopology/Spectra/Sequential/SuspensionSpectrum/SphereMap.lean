module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.TensorHomEquiv
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.ComponentClass
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.ZeroSphere
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.HomEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial

universe u
noncomputable section

namespace StableAdams.SuspensionSpectrumHomEquiv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.FreeSequentialSpectra
open StableAdams.SequentialMappingCone.SequentialCone

def vertexMap {X : PtSSet.{u}} (x : X.obj (op ⦋0⦌)) : ptS0 ⟶ X :=
  s0PlusIso.inv ≫ plusLift (SSet.yonedaEquiv.symm x)

theorem vertexMap_true {X : PtSSet.{u}} (x : X.obj (op ⦋0⦌)) :
    (vertexMap x).app (op ⦋0⦌) ⟨true⟩ = x := by
  change ((SSet.yonedaEquiv (X := toSSet.obj X)).symm x).app (op ⦋0⦌) (zeroSimplex _) = x
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  have he : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i
    fin_cases i
    rfl
  rw [he]
  exact ConcreteCategory.congr_hom (X.map_id _) x

def sphereMap {E : Spectrum.{u}} (x : (E.E 0).obj (op ⦋0⦌)) : StableAdams.FreeSequentialSpectra.sphere ⟶ E :=
  lift (vertexMap x)

theorem sphereMap_zero {E : Spectrum.{u}} (x : (E.E 0).obj (op ⦋0⦌)) :
    (sphereMap x).f 0 = vertexMap x := rfl

def sphereGenerator : StableAdams.FreeSequentialSpectra.sphere.{u}.stableHomotopyGroup 0 :=
  vertexStable StableAdams.FreeSequentialSpectra.sphere ⟨true⟩

theorem sphereMap_stable {E : Spectrum.{u}} (x : (E.E 0).obj (op ⦋0⦌)) :
    stableHomotopyGroupMap (sphereMap x) 0 sphereGenerator = vertexStable E x := by
  exact (vertexStable_natural (sphereMap x)
    (⟨true⟩ : StableAdams.FreeSequentialSpectra.sphere.E 0 _⦋0⦌)).trans
      (congrArg (vertexStable E) (vertexMap_true x))

theorem sphereMap_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (x : (E.E 0).obj (op ⦋0⦌)) :
    sphereMap x ≫ f = sphereMap ((f.f 0).app _ x) := by
  apply (freeEquiv ptS0 F).injective
  change vertexMap x ≫ f.f 0 = vertexMap ((f.f 0).app _ x)
  apply NatTrans.ext
  funext k
  apply Pointed.Hom.ext
  funext b
  obtain ⟨b⟩ := b
  cases b
  · exact ((f.f 0).app k).map_point
  · exact NatTrans.naturality_apply (f.f 0) (SimplexCategory.const k.unop ⦋0⦌ 0).op x

def sphereParameter {E : Spectrum.{u}} {K : SSet.{u}}
    (e : K ⟶ toSSet.obj (E.E 0)) : Spectrum.tensor StableAdams.FreeSequentialSpectra.sphere K ⟶ E :=
  (Enriched.baseEquiv K ptS0 E).symm
    ((unitorS0 (plus.obj K)).inv ≫ plusLift e)

theorem sphereParameter_zero {E : Spectrum.{u}} {K : SSet.{u}}
    (e : K ⟶ toSSet.obj (E.E 0)) :
    (sphereParameter e).f 0 = (unitorS0 (plus.obj K)).inv ≫ plusLift e := rfl

theorem sphereParameter_endpoint {E : Spectrum.{u}}
    (e : interval ⟶ toSSet.obj (E.E 0)) (i : Fin 2) :
    tensorEndpoint StableAdams.FreeSequentialSpectra.sphere i ≫ sphereParameter e =
      sphereMap (e.app (op ⦋0⦌) (endpoint i _)) := by
  apply (freeEquiv ptS0 E).injective
  apply NatTrans.ext
  funext k
  apply Pointed.Hom.ext
  funext b
  obtain ⟨b⟩ := b
  cases b
  · rfl
  · change e.app k (endpoint i k) =
      (E.E 0).map (SimplexCategory.const k.unop ⦋0⦌ 0).op
        (e.app (op ⦋0⦌) (endpoint i _))
    exact NatTrans.naturality_apply e
      (SimplexCategory.const k.unop ⦋0⦌ 0).op (endpoint i _)

def sphereEdgeHomotopy {E : Spectrum.{u}}
    {x y : (E.E 0).obj (op ⦋0⦌)}
    (e : (toSSet.obj (E.E 0)).Edge x y) :
    Spectrum.tensor StableAdams.FreeSequentialSpectra.sphere interval ⟶ E :=
  sphereParameter (SSet.yonedaEquiv.symm e.edge)

theorem sphereEdgeHomotopy_zero {E : Spectrum.{u}}
    {x y : (E.E 0).obj (op ⦋0⦌)}
    (e : (toSSet.obj (E.E 0)).Edge x y) :
    tensorEndpoint StableAdams.FreeSequentialSpectra.sphere 0 ≫ sphereEdgeHomotopy e = sphereMap x := by
  rw [sphereEdgeHomotopy, sphereParameter_endpoint]
  apply congrArg sphereMap
  change (E.E 0).map (SSet.stdSimplex.objEquiv (endpoint 0 (op ⦋0⦌))).op e.edge = x
  have he : SSet.stdSimplex.objEquiv.{u} (endpoint 0 (op ⦋0⦌)) = SimplexCategory.δ 1 := by
    ext i
    fin_cases i
    rfl
  rw [he]
  exact e.src_eq

theorem sphereEdgeHomotopy_one {E : Spectrum.{u}}
    {x y : (E.E 0).obj (op ⦋0⦌)}
    (e : (toSSet.obj (E.E 0)).Edge x y) :
    tensorEndpoint StableAdams.FreeSequentialSpectra.sphere 1 ≫ sphereEdgeHomotopy e = sphereMap y := by
  rw [sphereEdgeHomotopy, sphereParameter_endpoint]
  apply congrArg sphereMap
  change (E.E 0).map (SSet.stdSimplex.objEquiv (endpoint 1 (op ⦋0⦌))).op e.edge = y
  have he : SSet.stdSimplex.objEquiv.{u} (endpoint 1 (op ⦋0⦌)) = SimplexCategory.δ 0 := by
    ext i
    fin_cases i
    rfl
  rw [he]
  exact e.tgt_eq

end StableAdams.SuspensionSpectrumHomEquiv
