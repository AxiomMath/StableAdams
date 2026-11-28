module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.StructuralMapLift
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ComparisonNaturality
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree

@[expose] public section

/-! Degree transfer for the actual rigid quotient at a specified returned lift. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u

namespace StableAdams.RankOneFiberDegree

open private endomorphism_eq_nsmul_of_mono from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree

variable {A : RigSObj.{u}} (f : A ⟶ A) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) (i : Fin n)

local notation "Y" => (RF.obj A).X
local notation "Jt" => MonoidGamma.push d J
local notation "Q" => realizedBlockProjection Y d J i
local notation "P" => realizedStructuralTargetProjection Y d J i
local notation "a" => realizedBlockStructural Y d J i
local notation "c" => realizedStructuralBase Y d J
local notation "f₁" => realizedSectionMap (RF.map f) m J (zeroRS m)
local notation "f₂" => realizedSectionMap (RF.map f) n Jt (zeroRS n)
local notation "B₀" => SSet.toTop.obj (((RF.obj A).X.sec m J).obj (zeroRS m))

private abbrev blockReplacedHom := (show RigSHom Y Y from RF.map f)

/-- The map on the literal quotient fibre induced by the replaced endomorphism. -/
def replacedBlockFibreMap (b : B₀) :=
  fiberTopMap (realizedBlockMap Y d J i Y (blockReplacedHom f)) f₁
    (realizedBlockMap_projection Y d J i Y (blockReplacedHom f)) b

private theorem replacedBlockFibreMap_structural (b : B₀) :
    ∀ x : fiberTop Q b,
      a ((replacedBlockFibreMap f d J i b x).val) =
        (replacedFibreMap f n Jt (sing i) (c b) (realizedStructuralFibreMap Y d J i b x)).val :=
  fun x => ConcreteCategory.congr_hom
    (realizedStructuralProjection_natural Y d J i Y (blockReplacedHom f)) x.val

/-- A supplied lift of the block endomorphism has the scalar of the corresponding
singleton, on the actual strict quotient fibre and at the given anchor. -/
theorem replacedBlockFibreLiftEndpoint_scalar (b : B₀) (R : Type u) [CommRing R] (k s : ℕ)
    [SimplyConnectedSpace (SSet.toTop.obj (((Y).sec n Jt).obj (zeroRS n)))]
    (H : Clause3 Y d J i.succ)
    (hscalar : anchoredReplacedFibreHomologyMap R k f n Jt (sing i) (c b) (c b) =
      s • 𝟙 _)
    (γ : Path (f₁ b) b)
    (L : C(fiberTop Q b × I, SSet.toTop.obj (rQuot Y d J (blockSubset d.toFun i.succ))))
    (hL : ∀ z, Q (L z) = γ z.2)
    (h₀ : ∀ z, L (z, 0) = (replacedBlockFibreMap f d J i b z).val) :
    nH R k (TopCat.toSSet.map (fibreLiftEndpoint Q γ L hL)) = s • 𝟙 _ := by
  let j := realizedStructuralFibreMap Y d J i b
  have hw := H b
  rw [← realizedStructuralFibreMap_eq Y d J i b] at hw
  let e := weakSingularHomologyIso R k j hw
  let D := nH R k (TopCat.toSSet.map j)
  have hD : IsIso D := inferInstanceAs (IsIso e.hom)
  let b' := c b
  let t := replacedFibreMap f n Jt (sing i) b'
  let L' := (a).hom.comp L
  have hbase : c (f₁ b) = f₂ b' := ConcreteCategory.congr_hom
    (realizedStructuralBase_natural Y d J Y (blockReplacedHom f)) b
  let γ' : Path (f₂ b') b' :=
    ⟨(γ.map (c).hom.continuous).toContinuousMap, (γ.map (c).hom.continuous).source.trans hbase,
      (γ.map (c).hom.continuous).target⟩
  have hL' (z : fiberTop Q b × I) : P (L' z) = γ' z.2 :=
    structuralFibreLift_over Y d J i γ L hL z
  have h₀' (z : fiberTop Q b) : L' (z, 0) = ((j ≫ t) z).val :=
    (congrArg a (h₀ z)).trans (replacedBlockFibreMap_structural f d J i b z)
  have e₀ : fibreLiftEndpoint Q γ L hL ≫ j = fibreLiftEndpoint P γ' L' hL' :=
    structuralFibreLiftEndpoint_natural Y d J i γ L hL
  have h := fibreLiftEndpoint_homology P γ' L' hL' R k (j ≫ t) h₀'
  rw [← e₀, Functor.map_comp, nH_comp, Functor.map_comp, nH_comp] at h
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic γ'
    (PathConnectedSpace.somePath (f₂ b') b')
  have hγ : (monodromy R k P γ').hom =
      (orientationContinuation R k P (f₂ b') b').hom :=
    congrArg Iso.hom (monodromy_eq_of_homotopy R k P F)
  rw [hγ, Category.assoc] at h
  exact endomorphism_eq_nsmul_of_mono D
    (nH R k (TopCat.toSSet.map (fibreLiftEndpoint Q γ L hL)))
    (anchoredReplacedFibreHomologyMap R k f n Jt (sing i) b' b') s h hscalar

end StableAdams.RankOneFiberDegree
