module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.HomotopyInjective
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyPullback.Localization
import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.Conjugation
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalAnalyticSectionPiTwo
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalCompletionUnit
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.AdamsHomologyScalar
import StableAdams.AlgebraicTopology.Localization.Rationalization.HurewiczScalar
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.RankOneFiberDegree

/-- Detect a based power after applying an injective projection and returning along a path. -/
theorem path_power_of_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,X)) (g : C(Y,Y)) (i : C(X,Y)) (sq : i.comp f = g.comp i)
    (k c : ℕ) (x : X) (δ : Path (f x) x)
    (hi : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) i (x := x) rfl))
    (h : ∀ (γ : Path (g (i x)) (i x)) (w : HomotopyGroup (Fin (k+2)) _ (i x)),
      basepointChange γ (k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl w) = w ^ c)
    (v : HomotopyGroup (Fin (k+2)) _ x) :
    basepointChange δ (k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ c := by
  have hp : i (f x) = g (i x) := DFunLike.congr_fun sq x
  let γ := (δ.map i.continuous).cast hp.symm rfl
  have hc := SerreLocal.mapHom_comp_eq i f g i sq rfl hp rfl rfl v
  have hn := basepointChange_map' i hp rfl δ (k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v)
  apply hi
  calc
    _ = basepointChange γ (k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map i hp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v)) := hn.symm
    _ = basepointChange γ (k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map i rfl v)) :=
      congrArg _ hc
    _ = _ := (h γ _).trans ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom i rfl).map_pow v c).symm

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
private abbrev kap := kapAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev a := psiHatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev f := psiAFSTop p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

include hpq in
theorem markedHatAn_rationalSection_piTwo_power_along_path (J : Vec 1) (hJ : J ≠ zv (FinPt.of 1)) :
    let g := (rationalSourceSectionMap (a p q) 1 J (zeroRS 1)).hom
      ∀ z (δ : Path (g z) z) (v : HomotopyGroup (Fin 2) _ z),
        basepointChange δ 2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl v) = v ^ q := by
  intro g z δ v
  obtain ⟨hsc, htf⟩ := markedHatAn_rationalSection_sc_piTwoTorsionFree p q hpq 1 J (zeroRS 1)
  apply piTwo_power_along_path_of_rational_homology_scalar g z δ q (htf z) _ v
  apply homologyMap_nsmul_of_nH
  apply nH_singRealMap_nsmul
  have h := hatAn_marked_unary_zero_rational_nH_pow_actual p q hpq 1 J hJ
  rw [pow_one] at h
  exact h

include hpq in
theorem markedAFSSection_piTwo_power_along_path (J : Vec 1) (hJ : J ≠ zv (FinPt.of 1))
    (x : (SR.obj (markedGLSection 1 J (zeroRS 1))) _⦋0⦌)
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin 2)
      (SSet.toTop.obj (SR.obj (markedGLSection 1 J (zeroRS 1)))) (BKCompleteness.realPt _ x)), s • v = 0 → v = 0) :
    let op := (realizedSectionMap (f p q) 1 J (zeroRS 1)).hom
      ∀ z (δ : Path (op z) z) (v : HomotopyGroup (Fin 2) _ z),
        basepointChange δ 2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map op rfl v) = v ^ q := by
  intro op z δ v
  let g := (rationalSourceSectionMap (a p q) 1 J (zeroRS 1)).hom
  let i := (realizedAFSRationalProjection (kap p q) 1 J (zeroRS 1)).hom
  have sq := realizedAFSRationalProjection_natural (a p q) _
    (psiHatAn_kapAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)) 1 J (zeroRS 1)
  exact path_power_of_projection op g i (congrArg TopCat.Hom.hom sq) 0 q z δ
    (markedAFSSectionPi_injective p q hpq 0 1 J (zeroRS 1) x htf z)
    (markedHatAn_rationalSection_piTwo_power_along_path p q hpq J hJ _) v

end StableAdams.RankOneFiberDegree
