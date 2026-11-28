module

public import StableAdams.AlgebraicTopology.CellularHomology.BaseChange
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.AlgebraicTopology.Disk
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import all TauCeti.AlgebraicTopology.Singular.DiskSphere
import all TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import all TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import all TauCeti.AlgebraicTopology.Singular.Reduced
import all TauCeti.AlgebraicTopology.Singular.ReducedRelative
import all TauCeti.AlgebraicTopology.Singular.Sphere
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import all TauCeti.AlgebraicTopology.Sphere.Equator
import all TauCeti.Analysis.InnerProductSpace.OrthogonalLast
import all TauCeti.Geometry.Sphere.LinearIsometry
public import Mathlib.Topology.GDelta.MetrizableSpace
import all TauCeti.AlgebraicTopology.Singular.Homotopy.Basic
import all TauCeti.Topology.PathSpace.Moore
import all Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.DeformationRetract
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy
import all TauCeti.AlgebraicTopology.Sphere.Zero
import all TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import all TauCeti.Analysis.Normed.Module.Normalize
import all TauCeti.CategoryTheory.Limits.Shapes.Products
import all TauCeti.Topology.Category.TopPair
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coefficient change preserves the ratio of consecutive disk generators

Supporting API for the degree computation of the cellular differential of `j_{s,n,k}`; also an
ingredient of the integral base change of cellular chains.

`StableAdams.ArithmeticFractureSquare.CellularBaseChange.diskUnit R n` compares, through the canonical coefficient map
`b : R ⊗_ℤ H(-; ℤ) → H(-; R)`, Tau Ceti's chosen generators of `Hₙ(Dⁿ, Sⁿ⁻¹; ℤ)` and of
`Hₙ(Dⁿ, Sⁿ⁻¹; R)`. Here: `diskUnit R (m + 1) = diskUnit R m` for every `m ≥ 2`
(`diskUnit_succ_eq`). Route: `b` commutes with the Mayer–Vietoris connecting morphism
(`bAbs_mayerVietorisδ`, from the integral comparison of the Mayer–Vietoris short exact sequences
and `bMap_δ`), with the pair connecting morphism and with maps of spaces; Tau Ceti's generators are
built from these maps only (the disk generator is the connecting morphism followed by the sphere
generator, and the sphere generator is the Mayer–Vietoris suspension followed by the generator of the
equator), and linear isometries matching bases carry generators to generators.
-/

open CategoryTheory Limits TauCeti
open StableAdams.ArithmeticFractureSquare.IntegralCoeff StableAdams.ArithmeticFractureSquare.CellularBaseChange

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section BAbs

variable (R : Type u) [CommRing R]

/-- **`b` is natural in maps of simplicial sets.** -/
theorem bAbs_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    (tensR R).map (SSet.homologyMap f Zu.{u} n) ≫ bAbs R Y n =
      bAbs R X n ≫ SSet.homologyMap f (ModuleCat.of R R) n := by
  rw [bAbs, bMap_naturality_assoc, bAbs, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  congr 2
  exact absIso_naturality _ _ f

end BAbs

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section MayerVietoris

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

variable (R : Type u) [CommRing R] {X₁ X₂ X₃ X₄ : SSet.{u}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
  {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : IsPushout t l r b)

/-- The integral comparison of the Mayer–Vietoris short complexes. -/
def mvMap :
    (sq.map ((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj Zu.{u})).shortComplex.map
        (Fc (tensR R)) ⟶
      (sq.map ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))).shortComplex where
  τ₁ := (tAbs R X₁).hom
  τ₂ := biprod.lift ((Fc (tensR R)).map biprod.fst ≫ (tAbs R X₂).hom)
    ((Fc (tensR R)).map biprod.snd ≫ (tAbs R X₃).hom)
  τ₃ := (tAbs R X₄).hom
  comm₁₂ := by
    apply biprod.hom_ext
    · simp only [ShortComplex.map_f, Category.assoc, biprod.lift_fst, CommSq.shortComplex]
      rw [← Functor.map_comp_assoc, biprod.lift_fst]
      exact (absIso_naturality (tensR R) (eR R) t).symm
    · simp only [ShortComplex.map_f, Category.assoc, biprod.lift_snd, CommSq.shortComplex]
      rw [← Functor.map_comp_assoc, biprod.lift_snd, Functor.map_neg, Preadditive.neg_comp,
        Preadditive.comp_neg]
      congr 1
      exact (absIso_naturality (tensR R) (eR R) l).symm
  comm₂₃ := by
    change biprod.lift ((Fc (tensR R)).map biprod.fst ≫ (tAbs R X₂).hom)
        ((Fc (tensR R)).map biprod.snd ≫ (tAbs R X₃).hom) ≫ biprod.desc
          (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map r)
          (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map b) =
      (Fc (tensR R)).map (biprod.desc
        (((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj Zu.{u}).map r)
        (((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj Zu.{u}).map b)) ≫ (tAbs R X₄).hom
    rw [biprod.lift_desc, biprod.desc_eq, Functor.map_add, Preadditive.add_comp, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    congr 2
    · exact (absIso_naturality (tensR R) (eR R) r).symm
    · exact (absIso_naturality (tensR R) (eR R) b).symm

/-- **`b` commutes with the Mayer–Vietoris connecting morphism of a pushout of simplicial
sets.** -/
theorem bAbs_sset_mayerVietorisδ [Mono t] (n m : ℕ) (h : m + 1 = n) :
    (tensR R).map (SSet.mayerVietorisδ Zu.{u} sq n m h) ≫ bAbs R X₁ m =
      bAbs R X₄ n ≫ SSet.mayerVietorisδ (ModuleCat.of R R) sq n m h := by
  have := bMap_δ (tensR R) (SSet.shortExact_mayerVietorisShortComplex Zu.{u} sq)
    (SSet.shortExact_mayerVietorisShortComplex (ModuleCat.of R R) sq) (mvMap R sq) n m h
  simp only [bAbs, Category.assoc]
  exact this

/-- **`b` commutes with the Mayer–Vietoris connecting morphism of an open cover.** -/
theorem bAbs_mayerVietorisδ {X : TopCat.{u}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n m : ℕ) (h : m + 1 = n) :
    (tensR R).map (TopCat.mayerVietorisδ Zu.{u} hU hV hUV n m h) ≫
        bAbs R (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))) m =
      bAbs R (TopCat.toSSet.obj X) n ≫ TopCat.mayerVietorisδ (ModuleCat.of R R) hU hV hUV n m h := by
  have hs := bAbs_naturality R (X.smallSingularSubcomplex ![U, V]).ι n
  have key : (tensR R).map (TauCeti.smallSingularHomologyIso Zu.{u} ![U, V]
        (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) n).inv ≫
        bAbs R (X.smallSingularSubcomplex ![U, V] : SSet.{u}) n =
      bAbs R (TopCat.toSSet.obj X) n ≫ (TauCeti.smallSingularHomologyIso (ModuleCat.of R R) ![U, V]
        (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) n).inv := by
    rw [← cancel_mono (TauCeti.smallSingularHomologyIso (ModuleCat.of R R) ![U, V]
        (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) n).hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      TauCeti.smallSingularHomologyIso_hom]
    erw [← hs]
    rw [← Functor.map_comp_assoc]
    erw [Iso.inv_hom_id]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [TopCat.mayerVietorisδ, TopCat.mayerVietorisδ, Functor.map_comp, Category.assoc,
    bAbs_sset_mayerVietorisδ, reassoc_of% key]

end MayerVietoris

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Units

variable (R : Type u) [CommRing R]

/-- The comparison unit of a pair of generators `σZ : H_ℤ ≅ ℤ`, `σR : H_R ≅ R` through a
coefficient map `β : R ⊗ H_ℤ → H_R`. -/
def genUnit {HZ : ModuleCat.{u} ℤ} {HR : ModuleCat.{u} R} (σZ : HZ ≅ Zu.{u})
    (σR : HR ≅ ModuleCat.of R R) (β : (tensR R).obj HZ ⟶ HR) :
    ModuleCat.of R R ⟶ ModuleCat.of R R :=
  (eR R).inv ≫ (tensR R).map σZ.inv ≫ β ≫ σR.hom

/-- Comparison units are invariant under maps compatible with the generators and the coefficient
maps. -/
theorem genUnit_eq_of_comm {HZ HZ' : ModuleCat.{u} ℤ} {HR HR' : ModuleCat.{u} R}
    (σZ : HZ ≅ Zu.{u}) (σZ' : HZ' ≅ Zu.{u}) (σR : HR ≅ ModuleCat.of R R)
    (σR' : HR' ≅ ModuleCat.of R R) (β : (tensR R).obj HZ ⟶ HR) (β' : (tensR R).obj HZ' ⟶ HR')
    (φZ : HZ ⟶ HZ') (φR : HR ⟶ HR') (hZ : φZ ≫ σZ'.hom = σZ.hom) (hR : φR ≫ σR'.hom = σR.hom)
    (hβ : (tensR R).map φZ ≫ β' = β ≫ φR) :
    genUnit R σZ σR β = genUnit R σZ' σR' β' := by
  have hZ' : σZ.inv ≫ φZ = σZ'.inv := by
    rw [← cancel_mono σZ'.hom, Category.assoc, hZ, Iso.inv_hom_id, Iso.inv_hom_id]
  rw [genUnit, genUnit, ← hZ', Functor.map_comp, Category.assoc, reassoc_of% hβ, hR]

end Units

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open Metric

section Spheres

variable (R : Type u) [CommRing R]

/-- The comparison unit of the generator of `H_{k+1}(S(E))` determined by an orthonormal basis. -/
@[no_expose] def sphereUnit {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (b : OrthonormalBasis (Fin (k + 2)) ℝ E) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  genUnit R (reducedSingularHomologySphereIso Zu.{u} b)
    (reducedSingularHomologySphereIso (ModuleCat.of R R) b)
    (bAbs R (TopCat.toSSet.obj (TopCat.of (sphere (0 : E) 1))) (k + 1))

/-- Linear isometries matching bases preserve the comparison unit. -/
theorem sphereUnit_isometry {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}
    (b : OrthonormalBasis (Fin (k + 2)) ℝ E) (c : OrthonormalBasis (Fin (k + 2)) ℝ F)
    (f : E →ₗᵢ[ℝ] F) (hf : ∀ i, f (b i) = c i) :
    sphereUnit R b = sphereUnit R c :=
  genUnit_eq_of_comm R _ _ _ _ _ _ _ _
    (reducedSingularHomologySphereIso_hom_naturality Zu.{u} b c f hf)
    (reducedSingularHomologySphereIso_hom_naturality (ModuleCat.of R R) b c f hf)
    (bAbs_naturality R (TopCat.toSSet.map (TopCat.ofHom ⟨f.unitSphereMap,
      f.continuous_unitSphereMap⟩)) (k + 1))

end Spheres

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open Metric

section Succ

local instance {E : Type*} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

private theorem sphereSuccIso_hom_eq {C : Type*} [Category.{u} C] [HasCoproducts.{u} C] [Abelian C]
    (M : C) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)
    (k : ℕ) :
    (reducedSingularHomologySphereSuccIso M p (k + 1)).hom =
      TopCat.mayerVietorisδ M (X := TopCat.of (sphere (0 : E) 1)) isOpen_compl_singleton
          isOpen_compl_singleton (compl_singleton_union_compl_singleton_neg one_ne_zero p)
          (k + 2) (k + 1) ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun)) M
          (k + 1) := by
  have h3 := TopCat.reducedMayerVietorisδ_comp_ι M (X := TopCat.of (sphere (0 : E) 1))
    isOpen_compl_singleton isOpen_compl_singleton
    (compl_singleton_union_compl_singleton_neg one_ne_zero p) (k + 1)
  have h3' : TopCat.reducedMayerVietorisδ M (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) (k + 1) =
    TopCat.mayerVietorisδ M (X := TopCat.of (sphere (0 : E) 1)) isOpen_compl_singleton
          isOpen_compl_singleton (compl_singleton_union_compl_singleton_neg one_ne_zero p)
          (k + 2) (k + 1) :=
    (Category.comp_id _).symm.trans h3
  rw [reducedSingularHomologySphereSuccIso_hom]
  exact (Category.id_comp _).trans (congrArg (· ≫ _) h3')

end Succ

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open Metric

section SuccUnit

local instance {E : Type*} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

variable (R : Type u) [CommRing R]

theorem bAbs_sphereSucc {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : sphere (0 : E) 1) (k : ℕ) :
    (tensR R).map (TopCat.mayerVietorisδ Zu.{u} (X := TopCat.of (sphere (0 : E) 1))
        isOpen_compl_singleton isOpen_compl_singleton
        (compl_singleton_union_compl_singleton_neg one_ne_zero p) (k + 2) (k + 1) ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun))
            Zu.{u} (k + 1)) ≫
      bAbs R (TopCat.toSSet.obj (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))) (k + 1) =
    bAbs R (TopCat.toSSet.obj (TopCat.of (sphere (0 : E) 1))) (k + 2) ≫
      TopCat.mayerVietorisδ (ModuleCat.of R R) (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) (k + 2) (k + 1) ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun))
          (ModuleCat.of R R) (k + 1) := by
  rw [Functor.map_comp, Category.assoc, bAbs_naturality, ← Category.assoc, bAbs_mayerVietorisδ,
    Category.assoc]

/-- **The comparison unit is preserved by the suspension isomorphism** in degrees `≥ 2`. -/
theorem sphereUnit_succ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (b : OrthonormalBasis (Fin (k + 3)) ℝ E) :
    sphereUnit R b = sphereUnit R b.orthogonalLast := by
  set p : sphere (0 : E) 1 := ⟨b (Fin.last _), by simp⟩
  have hσ : ∀ {C : Type (u + 1)} [Category.{u} C] [HasCoproducts.{u} C] [Abelian C] (M : C),
      (reducedSingularHomologySphereSuccIso M p (k + 1)).hom ≫
        (reducedSingularHomologySphereIso M b.orthogonalLast).hom =
          (reducedSingularHomologySphereIso M b).hom := by
    intro C _ _ _ M
    rw [reducedSingularHomologySphereIso_succ M b]
    rfl
  refine genUnit_eq_of_comm R _ _ _ _ _ _ _ _ (hσ Zu.{u}) (hσ (ModuleCat.of R R)) ?_
  rw [sphereSuccIso_hom_eq, sphereSuccIso_hom_eq]
  exact bAbs_sphereSucc R p k

end SuccUnit

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open Metric

section Disk

variable (R : Type u) [CommRing R]

/-- The standard basis used by Tau Ceti for the sphere `TopCat.sphere n`. -/
abbrev stdBasis (n : ℕ) : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))) :=
  (EuclideanSpace.basisFun (ULift.{u} (Fin (n + 1))) ℝ).reindex Equiv.ulift

/-- The comparison unit of the standard generator of `H_{k+1}(S^{k+1})`. -/
@[no_expose] def topUnit (k : ℕ) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  genUnit R (reducedSingularHomologyTopCatSphereIso Zu.{u} (k + 1))
    (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (k + 1))
    (bAbs R (TopCat.toSSet.obj (TopCat.sphere.{u} (k + 1))) (k + 1))

theorem topUnit_eq (k : ℕ) : topUnit R k = sphereUnit R (stdBasis.{u} (k + 1)) :=
  genUnit_eq_of_comm R _ _ _ _ _ _ _ _
    (reducedSingularHomologyTopCatSphereIso_hom Zu.{u} (k + 1)).symm
    (reducedSingularHomologyTopCatSphereIso_hom (ModuleCat.of R R) (k + 1)).symm
    (bAbs_naturality R (TopCat.toSSet.map (TopCat.ofHom
      (diskBoundaryHomeomorph.{u} (k + 1 + 1)).toHomotopyEquiv.toFun)) (k + 1))

theorem diskUnit_eq_topUnit (k : ℕ) : diskUnit R (k + 2) = topUnit R k := by
  have hredR : (diskBoundaryPair.{u} (k + 2)).reducedSingularHomologyδ (ModuleCat.of R R) (k + 1) =
      (diskBoundaryPair.{u} (k + 2)).singularHomologyδ (ModuleCat.of R R) (k + 2) (k + 1) :=
    (Category.comp_id _).symm.trans
      ((diskBoundaryPair.{u} (k + 2)).reducedSingularHomologyδ_comp_ι (ModuleCat.of R R) (k + 1))
  have e1 : (singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) (k + 2)).hom =
      (diskBoundaryPair.{u} (k + 2)).singularHomologyδ (ModuleCat.of R R) (k + 2) (k + 1) ≫
        (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (k + 1)).hom :=
    (singularHomologyDiskBoundaryPairIso_succ_hom (ModuleCat.of R R) (k + 1)).trans
      (congrArg (· ≫ _) hredR)
  have e2 : (singularHomologyDiskBoundaryPairIso Zu.{u} (k + 2)).inv ≫
      (diskBoundaryPair.{u} (k + 2)).singularHomologyδ Zu.{u} (k + 2) (k + 1) =
        (reducedSingularHomologyTopCatSphereIso Zu.{u} (k + 1)).inv :=
    (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ Zu.{u} (k + 1)).trans
      (Category.comp_id _)
  have e3 := b_homologyδ R (TopPair.toSSetPair.obj (diskBoundaryPair.{u} (k + 2))) (k + 2) (k + 1)
    rfl
  change (eR R).inv ≫ (tensR R).map (singularHomologyDiskBoundaryPairIso Zu.{u} (k + 2)).inv ≫
      b R (TopPair.toSSetPair.obj (diskBoundaryPair.{u} (k + 2))) (k + 2) ≫
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) (k + 2)).hom =
    (eR R).inv ≫ (tensR R).map (reducedSingularHomologyTopCatSphereIso Zu.{u} (k + 1)).inv ≫
      bAbs R (TopCat.toSSet.obj (TopCat.sphere.{u} (k + 1))) (k + 1) ≫
        (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (k + 1)).hom
  refine congrArg ((eR R).inv ≫ ·) ?_
  refine (congrArg (fun t => (tensR R).map (singularHomologyDiskBoundaryPairIso Zu.{u} (k + 2)).inv ≫
      b R (TopPair.toSSetPair.obj (diskBoundaryPair.{u} (k + 2))) (k + 2) ≫ t) e1).trans ?_
  refine (congrArg ((tensR R).map (singularHomologyDiskBoundaryPairIso Zu.{u} (k + 2)).inv ≫ ·)
    (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun t => (tensR R).map (singularHomologyDiskBoundaryPairIso Zu.{u} (k + 2)).inv ≫
    t ≫ (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (k + 1)).hom) e3.symm).trans ?_
  refine (congrArg ((tensR R).map (singularHomologyDiskBoundaryPairIso Zu.{u} (k + 2)).inv ≫ ·)
    (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ _) ?_
  exact ((tensR R).map_comp _ _).symm.trans (congrArg (tensR R).map e2)


end Disk

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Final

variable (R : Type u) [CommRing R]

/-- **Coefficient change preserves the ratio of consecutive disk generators**:
`diskUnit R (m + 1) = diskUnit R m` for `m ≥ 2`. -/
theorem diskUnit_succ_eq (k : ℕ) : diskUnit R (k + 3) = diskUnit R (k + 2) := by
  let b := stdBasis.{u} (k + 2)
  let f := (b.orthogonalLast.repr.trans (stdBasis.{u} (k + 1)).repr.symm).toLinearIsometry
  have hf : ∀ i, f (b.orthogonalLast i) = stdBasis.{u} (k + 1) i := fun i => by
    simp [f]
  calc diskUnit R (k + 3) = topUnit R (k + 1) := diskUnit_eq_topUnit R (k + 1)
    _ = sphereUnit R b := topUnit_eq R (k + 1)
    _ = sphereUnit R b.orthogonalLast := sphereUnit_succ R b
    _ = sphereUnit R (stdBasis.{u} (k + 1)) := sphereUnit_isometry R _ _ f hf
    _ = topUnit R k := (topUnit_eq R k).symm
    _ = diskUnit R (k + 2) := (diskUnit_eq_topUnit R k).symm

theorem diskUnit_succ_eq' (m : ℕ) (hm : 2 ≤ m) : diskUnit R (m + 1) = diskUnit R m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  exact diskUnit_succ_eq R k

end Final

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
