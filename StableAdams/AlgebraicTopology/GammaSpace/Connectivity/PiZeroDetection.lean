module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.BottomHomologyIso
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.LevelUniverseZero
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PiZero
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Detecting `π₀` isomorphisms of `∇` by reduced homology

**`isIso_stableHomotopyGroupMap_nabla_zero_of_redHomology`**: for a Γ-map `φ : B ⟶ B'` of Γ-spaces (universe `0`), if `φ`
induces isomorphisms `H̃_{k+2}(∇(B)_{k+2}; ℤ) ≅ H̃_{k+2}(∇(B')_{k+2}; ℤ)` for every `k`, then `∇φ` is an
isomorphism on `π₀^{seq}`. Both realized levels are `(k+1)`-connected (`subsingleton_pi_nablaLevel`), so the natural
Hurewicz isomorphism, the reduced/unreduced comparison and the unit quasi-isomorphism transport the homology
isomorphism to `π_{k+2}`; the sequential diagrams are then levelwise isomorphic.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.KGeom

variable {B B' : GammaSpace.{0}} (φ : B ⟶ B')

/-- The realized level map of a Γ-map. -/
abbrev nablaTop (n : ℕ) :
    C(SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n)), SSet.toTop.obj (PtSSet.toSSet.obj (B'.nablaLevel n))) :=
  (SSet.toTop.map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ n))).hom

theorem nablaTop_realBase (n : ℕ) :
    nablaTop φ n (PtSSet.realBase (B.nablaLevel n)) = PtSSet.realBase (B'.nablaLevel n) :=
  Spectrum.realBase_naturality _

/-- **Reduced homology to singular homology of the realization.** -/
theorem isIso_singHomology_of_redHomology (k : ℕ)
    (h : IsIso (homologyMap (redChainsMap (ModuleCat.of ℤ ℤ) (GammaSpace.nablaLevelMap φ (k + 2))) (k + 2))) :
    IsIso (homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTop.map
      (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ (k + 2))))) (ModuleCat.of ℤ ℤ)) (k + 2)) := by
  let ψ := GammaSpace.nablaLevelMap φ (k + 2)
  let R := ModuleCat.of ℤ ℤ
  have h1 := isIso_homologyMap_redπ R (B.nablaLevel (k + 2)) (k + 2) (by omega)
  have h2 := isIso_homologyMap_redπ R (B'.nablaLevel (k + 2)) (k + 2) (by omega)
  have sq := congrArg (fun f => homologyMap f (k + 2)) (redπ_naturality R ψ)
  simp only [homologyMap_comp] at sq
  have hunred : IsIso (homologyMap (SSet.chainComplexMap (PtSSet.toSSet.map ψ) R) (k + 2)) := by
    have : IsIso (homologyMap (SSet.chainComplexMap (PtSSet.toSSet.map ψ) R) (k + 2) ≫
        homologyMap (redπ R (B'.nablaLevel (k + 2))) (k + 2)) := by
      rw [sq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (homologyMap (redπ R (B'.nablaLevel (k + 2))) (k + 2))
  have u2 := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ (PtSSet.toSSet.obj (B'.nablaLevel (k + 2))) (k + 2)
  have u1 := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ (PtSSet.toSSet.obj (B.nablaLevel (k + 2))) (k + 2)
  have sq2 := congrArg (fun f => homologyMap f (k + 2))
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.chainComplexMap_unit_naturality ℤ (PtSSet.toSSet.map ψ))
  simp only [homologyMap_comp] at sq2
  have : IsIso (homologyMap (SSet.chainComplexMap (sSetTopAdj.unit.app (PtSSet.toSSet.obj (B.nablaLevel (k + 2)))) R)
      (k + 2) ≫ homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTop.map (PtSSet.toSSet.map ψ))) R)
        (k + 2)) := by
    erw [← sq2]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hunred u2
  exact IsIso.of_isIso_comp_left (homologyMap (SSet.chainComplexMap
    (sSetTopAdj.unit.app (PtSSet.toSSet.obj (B.nablaLevel (k + 2)))) R) (k + 2)) _

theorem bijective_map_of_redHomology (k : ℕ)
    (h : IsIso (homologyMap (redChainsMap (ModuleCat.of ℤ ℤ) (GammaSpace.nablaLevelMap φ (k + 2))) (k + 2))) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 2)) (nablaTop φ (k + 2)) (nablaTop_realBase φ (k + 2))) := by
  have hX := subsingleton_pi_nablaLevel B (k + 2)
  have hY := subsingleton_pi_nablaLevel B' (k + 2)
  let g := nablaTop φ (k + 2)
  let eX := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := k) hX
  let eY := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := k) hY
  have hH : IsIso (homologyMap ((TauCeti.singularChains ℤ).map (TopCat.ofHom g)) (k + 2)) :=
    isIso_singHomology_of_redHomology φ k h
  have hHb := (ConcreteCategory.isIso_iff_bijective _).1 hH
  have hnat := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_naturality hX hY g (nablaTop_realBase φ (k + 2))
  have hfac : HomotopyGroup.map (N := Fin (k + 2)) g (nablaTop_realBase φ (k + 2)) =
      fun a => Additive.toMul (eY.symm (homologyMap ((TauCeti.singularChains ℤ).map
        (TopCat.ofHom g)) (k + 2) (eX (Additive.ofMul a)))) := by
    funext a
    change _ = Additive.toMul (eY.symm (homologyMap ((TauCeti.singularChains ℤ).map
        (TopCat.ofHom g)) (k + 2) (eX (Additive.ofMul a))))
    rw [hnat (Additive.ofMul a), AddEquiv.symm_apply_apply]
    rfl
  rw [hfac]
  exact Additive.toMul.bijective.comp (eY.symm.bijective.comp (hHb.comp (eX.bijective.comp Additive.ofMul.bijective)))

/-- **`π₀` detection by reduced homology.** -/
theorem isIso_stableHomotopyGroupMap_nabla_zero_of_redHomology
    (h : ∀ k : ℕ, IsIso (homologyMap (redChainsMap (ModuleCat.of ℤ ℤ) (GammaSpace.nablaLevelMap φ (k + 2))) (k + 2))) :
    IsIso (Spectrum.stableHomotopyGroupMap (GammaSpace.nablaMap φ) 0) := by
  have key : ∀ N s, N = s + 2 →
      IsIso (AddCommGrpCat.ofHom (Spectrum.levelHom (GammaSpace.nablaMap φ) N s).toAdditive) := by
    rintro N s rfl
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (basedHomotopyGroupMap (nablaTop φ (s + 2)) (nablaTop_realBase φ (s + 2)))
    rw [basedHomotopyGroupMap_eq_map]
    exact bijective_map_of_redHomology φ s (h s)
  have happ : ∀ k, IsIso ((Spectrum.stableDiagramMap (GammaSpace.nablaMap φ) 0).app k) := fun k => by
    simp only [Spectrum.stableDiagramMap, NatTrans.ofSequence_app]
    exact key _ _ (by simp [Spectrum.stableN0, Spectrum.stableS0]; omega)
  have : IsIso (Spectrum.stableDiagramMap (GammaSpace.nablaMap φ) 0) := NatIso.isIso_of_isIso_app _
  exact Functor.map_isIso (colim : (ℕ ⥤ AddCommGrpCat.{0}) ⥤ AddCommGrpCat.{0}) (Spectrum.stableDiagramMap _ 0)

end StableAdams.ConnectiveComplexKTheory.HZ
