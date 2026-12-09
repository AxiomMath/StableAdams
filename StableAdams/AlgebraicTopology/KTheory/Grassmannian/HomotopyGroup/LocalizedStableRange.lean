module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
public import StableAdams.AlgebraicTopology.KTheory.BU.SingularColimit
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiberUniverseZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberFiniteType
import StableAdams.RingTheory.Localization.TensorIntAtPrime
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.UnitHomotopyGroup
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.KTheory.BU.HomotopyStableRange
import StableAdams.AlgebraicTopology.KTheory.BU.GrassmannianSimplyConnected
import StableAdams.AlgebraicTopology.KTheory.BU.UnitaryStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ConnectiveComplexKTheory.KGeom
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

private abbrev realMap {K L : SSet.{0}} (f : K ⟶ L) := (SSet.toTop.map f).hom
private abbrev gradeUnit (p : ℕ) [Fact p.Prime] (K : SSet.{0}) := realMap ((varthetaNat p).app K)

private theorem gradeUnit_pi_localization (p : ℕ) [Fact p.Prime] {K : SSet.{0}}
    (hK : SCFG K) (x : K _⦋0⦌) (k : ℕ) :
    IsLocalizedModule (LocCrit.Sp p)
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (gradeUnit p K)
        (rfl : gradeUnit p K (vPt K x) = _)).toAdditive.toIntLinearMap := by
  let := hK.1
  have hH n := (finite_singH_zero_iff K n).2 (hK.2 n)
  have hid : gradeUnit p K = (realMap (𝟙 ((pUFunctor p).obj K))).comp (gradeUnit p K) := by
    unfold realMap
    rw [SSet.toTop.map_id]
    rfl
  obtain ⟨e, he⟩ := transport_pi p (𝟙 ((pUFunctor p).obj K)) (SSetW.isWeakEquivalence_of_isIso _)
    x hH (gradeUnit p K) hid k
  exact TensorLoc.loc_of_tensor p _ e he

/-- An isomorphism on a higher based homotopy group remains an isomorphism
after applying the specified componentwise localization functor. -/
private theorem pUMap_pi_bijective {K L : SSet.{0}} (p : ℕ) [Fact p.Prime]
    (f : K ⟶ L) (hK : SCFG K) (hL : SCFG L) (x : K _⦋0⦌) (k : ℕ)
    (hf : Function.Bijective (homotopyGroupMap (Fin (k + 2)) (realMap f) (vPt K x))) :
    Function.Bijective (homotopyGroupMap (Fin (k + 2)) (realMap ((pUFunctor p).map f))
      (gradeUnit p K (vPt K x))) := by
  let a := vPt K x
  let y := f.app _ x
  let b := vPt L y
  let g := realMap f
  let g' := realMap ((pUFunctor p).map f)
  let u := gradeUnit p K
  let v := gradeUnit p L
  have h₀ : g a = b := vPt_natural f x
  have hn : f ≫ (varthetaNat p).app L = (varthetaNat p).app K ≫ (pUFunctor p).map f :=
    (varthetaNat p).naturality f
  have hcomp : v.comp g = g'.comp u := by
    have h := congrArg SSet.toTop.map hn
    rw [SSet.toTop.map_comp, SSet.toTop.map_comp] at h
    exact congrArg (fun t => t.hom) h
  have h₁ : g' (u a) = v b :=
    (DFunLike.congr_fun hcomp a).symm.trans (congrArg v h₀)
  let ul := (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) u (rfl : u a = u a)).toAdditive.toIntLinearMap
  let vl := (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) v (rfl : v b = v b)).toAdditive.toIntLinearMap
  let gl := (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) g h₀).toAdditive.toIntLinearMap
  let gl' := (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) g' h₁).toAdditive.toIntLinearMap
  have : IsLocalizedModule (LocCrit.Sp p) ul := gradeUnit_pi_localization p hK x k
  have : IsLocalizedModule (LocCrit.Sp p) vl := gradeUnit_pi_localization p hL y k
  have sq : gl' ∘ₗ ul = vl ∘ₗ gl := by
    ext t
    apply Additive.toMul.injective
    exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g' h₁ u rfl t).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr hcomp.symm _ _ t).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply v rfl g h₀ t).symm)
  have he : gl' = IsLocalizedModule.map (LocCrit.Sp p) ul vl gl := by
    apply IsLocalizedModule.ext (LocCrit.Sp p) ul (IsLocalizedModule.map_units vl)
    rw [IsLocalizedModule.map_comp]
    exact sq
  have hb : Function.Bijective gl := by
    exact bijective_sffc01_transport g a h₀ hf
  have hbij : Function.Bijective gl' := by
    rw [he]
    exact ⟨IsLocalizedModule.map_injective _ _ _ _ hb.injective,
      IsLocalizedModule.map_surjective _ _ _ _ hb.surjective⟩
  rw [← sffc_map_eq]
  have transport (z : SSet.toTop.obj ((pUFunctor p).obj L)) (hz : g' (u a) = z) :
      Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) g' hz) →
        Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) g'
          (rfl : g' (u a) = g' (u a))) := by
    subst z
    exact id
  exact transport _ h₁ hbij

/-- In the stable range, the actual localized finite-rank Grassmannian
stage inclusion is an isomorphism on each higher homotopy group. -/
theorem placLocalizedGrassmannianStage_pi_bijective (p : ℕ) [Fact p.Prime]
    (m k : ℕ) (hk : k + 2 ≤ 2 * m)
    (x : (TopCat.toSSet.obj (TopCat.of (Ginf m))) _⦋0⦌) :
    Function.Bijective (homotopyGroupMap (Fin (k + 2))
      (realMap ((pUFunctor p).map (TopCat.toSSet.map (TopCat.ofHom (stgSC m)))))
      (gradeUnit p (TopCat.toSSet.obj (TopCat.of (Ginf m)))
        (vPt (TopCat.toSSet.obj (TopCat.of (Ginf m))) x))) := by
  let K := TopCat.toSSet.obj (TopCat.of (Ginf m))
  let f := TopCat.toSSet.map (TopCat.ofHom (stgSC m))
  have hK : SCFG K := ⟨StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.sc_sing (TopCat.of (Ginf m)), fgm_Ginf m⟩
  apply pUMap_pi_bijective p f hK scfg_BUst x k
  let ε := (sSetTopAdj.counit.app (TopCat.of (Ginf m))).hom
  let η := (sSetTopAdj.counit.app (TopCat.of BUst)).hom
  have hnat : SSet.toTop.map f ≫ sSetTopAdj.counit.app (TopCat.of BUst) =
      sSetTopAdj.counit.app (TopCat.of (Ginf m)) ≫ TopCat.ofHom (stgSC m) :=
    sSetTopAdj.counit.naturality (TopCat.ofHom (stgSC m))
  have h : η.comp (realMap f) = (stgSC m).comp ε :=
    congrArg (fun t => TopCat.Hom.hom t) hnat
  have hc := (KanQuillen.isWeakHomotopyEquivalence_counit (TopCat.of (Ginf m))).2 (k + 1) (vPt K x)
  have hd := bijective_pi_stgS_stable m (k + 1) (by omega) (ε (vPt K x))
  have hm : Function.Bijective (homotopyGroupMap (Fin (k + 2)) (η.comp (realMap f)) (vPt K x)) := by
    rw [h, homotopyGroupMap_comp]
    exact hd.comp hc
  rw [homotopyGroupMap_comp] at hm
  have hη := (KanQuillen.isWeakHomotopyEquivalence_counit (TopCat.of BUst)).2 (k + 1)
    (realMap f (vPt K x))
  exact ⟨hm.injective.of_comp, fun y => by
    obtain ⟨a, ha⟩ := hm.surjective (homotopyGroupMap _ η _ y)
    exact ⟨a, hη.injective ha⟩⟩

end StableAdams.PLocalStableAdamsConjecture
