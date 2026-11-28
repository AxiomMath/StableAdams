module

public import StableAdams.AlgebraicTopology.Hurewicz.DegreeOne
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import Std.Internal.Order.Automation
import TauCeti.Algebra.Homology.ModuleCat.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory TauCeti.TopCat
open TauCeti (singularChains singularChains_d_pathChain pathChain singularChains_map_f_pathChain)
open StableAdams.McDuffSegalGroupCompletion.HurewiczOne
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem loopClass_naturality {X Y : TopCat.{1}} (f : X ⟶ Y) {x : X}
    (γ : Path x x) :
    (HomologicalComplex.homologyMap ((singularChains (ULift.{1} ℤ)).map f) 1)
        (H₁AddEquivHomology X (loopClass γ)) =
      H₁AddEquivHomology Y (loopClass (γ.map f.hom.continuous)) := by
  let K := (singularChains (ULift.{1} ℤ)).obj X
  let L := (singularChains (ULift.{1} ℤ)).obj Y
  let φ := (singularChains (ULift.{1} ℤ)).map f
  have hc : K.d 1 0 (pathChain (ULift.{1} ℤ) γ.toContinuousMap) = 0 := by
    rw [singularChains_d_pathChain]
    simp
  let z := K.moduleCatCyclesMk (pathChain (ULift.{1} ℤ) γ.toContinuousMap) 0 (by simp) hc
  have hz : (K.iCycles 1).hom z = pathChain (ULift.{1} ℤ) γ.toContinuousMap :=
    K.iCycles_moduleCatCyclesMk 1 _ 0 (by simp) hc
  rw [H₁AddEquivHomology_loopClass γ z hz]
  have hm := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality φ 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hm
  rw [hm]
  symm
  apply H₁AddEquivHomology_loopClass
  have hi := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i φ 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
  rw [hi, hz, singularChains_map_f_pathChain]
  rfl

theorem lifted_homologyOne_isIso_of_piOne {X Y : TopCat.{1}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) (x : X) (h : Function.Bijective (basedHomotopyGroupMap (N := Fin 1) f.hom (x := x) rfl)) :
    IsIso (HomologicalComplex.homologyMap ((singularChains (ULift.{1} ℤ)).map f) 1) := by
  let P := HomotopyGroup.pi1MulEquivFundamentalGroup (X := X) (x := x)
  let Q := HomotopyGroup.pi1MulEquivFundamentalGroup (X := Y) (x := f x)
  let E := (P.symm.trans (MulEquiv.ofBijective (basedHomotopyGroupHom (N := Fin 1) f.hom (x := x) rfl) h)).trans Q
  let H := (hurewiczHomologyAddEquiv x).symm.trans
    (E.abelianizationCongr.toAdditive.trans (hurewiczHomologyAddEquiv (f x)))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  convert H.bijective using 1
  funext v
  obtain ⟨b, rfl⟩ := (hurewiczHomologyAddEquiv x).surjective v
  obtain ⟨g,hg⟩ := Quotient.exists_rep b.toMul
  change Additive.ofMul (Group.Abelianization.of g) = b at hg
  subst b
  let q := FundamentalGroup.toPath g
  have hq : FundamentalGroup.fromPath q = g := rfl
  rw [← hq]
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [hurewiczHomologyAddEquiv_ofMul_of_mk]
  refine (loopClass_naturality f γ).trans ?_
  apply Eq.symm
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk γ]
  change hurewiczHomologyAddEquiv (f x) (E.abelianizationCongr.toAdditive
    ((hurewiczHomologyAddEquiv x).symm ((hurewiczHomologyAddEquiv x) _))) = _
  rw [AddEquiv.symm_apply_apply]
  exact hurewiczHomologyAddEquiv_ofMul_of_mk (γ.map f.hom.continuous)

open StableAdams.McDuffSegalGroupCompletion StableAdams.ArithmeticFractureSquare.SimplicialModel

theorem lifted_simplicial_homologyOne_isIso_of_piOne {K L : SSet.{1}}
    [PathConnectedSpace (SSet.toTop.obj K)] [PathConnectedSpace (SSet.toTop.obj L)]
    (f : K ⟶ L) (x : SSet.toTop.obj K) (h : Function.Bijective (basedHomotopyGroupMap
      (N := Fin 1) (SSet.toTop.map f).hom (x := x) rfl)) :
    IsIso (SSet.homologyMap f liftedIntegerCoefficient 1) := by
  let F := SSet.toTop.map f
  have hi : IsIso (SSet.homologyMap (TopCat.toSSet.map F) liftedIntegerCoefficient 1) :=
    lifted_homologyOne_isIso_of_piOne F x h
  have hK := isIso_homologyMap_unit (ULift.{1} ℤ) K 1
  have hL := isIso_homologyMap_unit (ULift.{1} ℤ) L 1
  have sq := congrArg (fun g => SSet.homologyMap g liftedIntegerCoefficient 1) (sSetTopAdj.unit.naturality f)
  simp only [Functor.id_map, Functor.comp_map, SSet.homologyMap_comp] at sq
  exact IsIso.of_isIso_fac_right sq

end StableAdams.EvenPicardSpectrum.MayRectification
