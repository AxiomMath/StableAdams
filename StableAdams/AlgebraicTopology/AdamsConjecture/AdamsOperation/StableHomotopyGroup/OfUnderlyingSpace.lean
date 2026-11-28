module

import all StableAdams.AlgebraicTopology.Picard.DegreeFiber.BasepointPathIndependence
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.StableGroupsLocal
import StableAdams.Topology.Homotopy.HomotopyPullback.Localization
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.WeakEquivalence

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.AlgebraicPermutativeCategories.RankLocal
open StableAdams.RankOneFiberDegree StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare
open private basepointChange_eq_of_trivialLoop basepointChange_loop_path from StableAdams.AlgebraicTopology.Picard.DegreeFiber.BasepointPathIndependence

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

open scoped unitInterval

private abbrev pg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (d : ℕ) :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin d) f h

private theorem power_of_entrance {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, X)) (g : C(Y, Y)) (i : C(X, Y)) (sq : i.comp f = g.comp i)
    (n c : ℕ) {x : X} (δ : Path (f x) x)
    (hi : Function.Surjective (homotopyGroupMap (Fin (n + 1)) i x))
    (h : ∀ v, basepointChange δ (n + 1) (pg f rfl (n + 1) v) = v ^ c) :
    ∃ ρ : Path (g (i x)) (i x), ∀ w, basepointChange ρ (n + 1) (pg g rfl (n + 1) w) = w ^ c := by
  let hd : i (f x) = g (i x) := DFunLike.congr_fun sq x
  let ρ := (δ.map i.continuous).cast hd.symm rfl
  refine ⟨ρ, ?_⟩
  intro w
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.homotopyGroupMap_eq_sffc] at hi
  obtain ⟨v, rfl⟩ := hi w
  have hc := StableAdams.ArithmeticFractureSquare.SerreLocal.mapHom_comp_eq i f g i sq rfl hd rfl rfl v
  calc
    _ = basepointChange ρ (n + 1) (pg i hd (n + 1) (pg f rfl (n + 1) v)) :=
      congrArg _ hc.symm
    _ = pg i rfl (n + 1) (basepointChange δ (n + 1) (pg f rfl (n + 1) v)) :=
      basepointChange_map' i hd rfl δ _ _
    _ = _ := (congrArg (pg i rfl (n + 1)) (h v)).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom i rfl).map_pow v c)

private def transR_reflPath {X : Type*} [TopologicalSpace X] {z : X} (α : Path z z) :
    Path (transR α (Path.refl z)) α := by
  let H := Path.Homotopy.reflTrans α
  exact ⟨⟨H.eval, Path.continuous_uncurry_iff.1 (H.continuous.comp continuous_id)⟩,
    H.eval_zero, H.eval_one⟩

private def transR_track {X : Type*} [TopologicalSpace X] {z : X} {α β : Path z z}
    (δ : Path α β) : (transR (x := z) α).Homotopy (transR (x := z) β) where
  toFun t := t.2.trans (δ t.1)
  continuous_toFun := Path.continuous_trans.comp (continuous_snd.prodMk (δ.continuous.comp continuous_fst))
  map_zero_left t := congrArg (Path.trans t) δ.source
  map_one_left t := congrArg (Path.trans t) δ.target

/-- A power at any loop with a return path determines the power at the constant loop. -/
theorem pathPost_pow_of_return {X : Type*} [TopologicalSpace X] (f : C(X, X))
    {z : X} (hz : f z = z) (α : Path z z) (δ : Path (pathPost f hz α) α) (n c : ℕ)
    (h : ∀ w, basepointChange δ (n + 1) (pg (pathPost f hz) rfl (n + 1) w) = w ^ c)
    (v : HomotopyGroup (Fin (n + 1)) (Path z z) (Path.refl z)) :
    pg (pathPost f hz) (pathPost_refl f hz) (n + 1) v = v ^ c := by
  let P := pathPost f hz
  let e := Path.refl z
  let T := transR (x := z) α
  let T' := transR (x := z) (P α)
  let ω := transR_reflPath α
  let H := transR_track δ
  let γ := homotopyTrack H e
  have he : P e = e := pathPost_refl f hz
  have hPT : P (T e) = T' e :=
    (DFunLike.congr_fun (pathPost_comp_transR f hz α) e).trans (congrArg T' he)
  let ω' := (ω.map P.continuous).cast hPT.symm rfl
  have hc := StableAdams.ArithmeticFractureSquare.SerreLocal.mapHom_comp_eq P T T' P
    (pathPost_comp_transR f hz α) rfl hPT he rfl v
  have hn := basepointChange_map' P hPT rfl ω _ (pg T rfl (n + 1) v)
  have paths : basepointChange (ω'.trans δ) (n + 1) = basepointChange (γ.trans ω) (n + 1) := by
    apply Equiv.ext
    exact basepointChange_eq_of_trivialLoop _ _ _ (basepointChange_loop_path _ n)
  have ht := basepointChange_homotopy H e (n + 1)
    (pg P he (n + 1) v)
  have hdiag : basepointChange ω (n + 1)
      (pg T rfl (n + 1) (pg P he (n + 1) v)) =
      basepointChange δ (n + 1)
        (pg P rfl (n + 1) (basepointChange ω (n + 1) (pg T rfl (n + 1) v))) := by
    symm
    calc
      _ = basepointChange δ (n + 1)
          (basepointChange ω' (n + 1) (pg P hPT (n + 1) (pg T rfl (n + 1) v))) :=
        congrArg (basepointChange δ (n + 1)) hn.symm
      _ = basepointChange (ω'.trans δ) (n + 1) (pg P hPT (n + 1) (pg T rfl (n + 1) v)) := by
        rw [basepointChange_trans]
        rfl
      _ = basepointChange (γ.trans ω) (n + 1) (pg T' rfl (n + 1) (pg P he (n + 1) v)) := by
        rw [paths]
        exact congrArg (basepointChange (γ.trans ω) (n + 1)) hc
      _ = _ := by
        rw [basepointChange_trans]
        exact congrArg (basepointChange ω (n + 1)) ht
  have hmult := ((basepointChangeMulEquiv ω (n + 1)).toMonoidHom.comp
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom T rfl)).map_pow v c
  have hT : Function.Injective (pg T (rfl : T e = T e) (n + 1)) := by
    exact (congrArg Function.Injective (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.homotopyGroupMap_eq_sffc
      (Fin (n + 1)) T e)).mp ((isWeakHomotopyEquivalence_transR α).2 n e).injective
  apply hT
  apply (basepointChange ω (n + 1)).injective
  exact hdiag.trans ((h _).trans hmult.symm)

/-- The actual adjoint of an Ω-spectrum identifies the power on a rank component with
the power at the spectrum basepoint. -/
theorem omegaZero_pow_of_return {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum) (f : E ⟶ E)
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (E.E 0))) (δ : Path (rl f 0 x) x) (n c : ℕ)
    (h : ∀ w, basepointChange δ (n + 1) (pg (rl f 0) rfl (n + 1) w) = w ^ c)
    (v : HomotopyGroup (Fin (n + 1)) _ (E.rb 0)) :
    pg (rl f 0) (rl_pt f 0) (n + 1) v = v ^ c := by
  let A := E.realAdjoint 0
  let F := rl f 0
  let P := pathPost (rl f 1) (rl_pt f 1)
  let sq := realAdjoint_naturality f 0
  let e : A (F x) = P (A x) := DFunLike.congr_fun sq x
  let ρ := (δ.map A.continuous).cast e.symm rfl
  have hdet : ∀ w, basepointChange ρ (n + 1) (pg P rfl (n + 1) w) = w ^ c := by
    have hs := (hE 0).2 n x
    rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.homotopyGroupMap_eq_sffc] at hs
    intro w
    obtain ⟨a, rfl⟩ := hs.surjective w
    have hc := StableAdams.ArithmeticFractureSquare.SerreLocal.mapHom_comp_eq A F P A sq rfl e rfl rfl a
    calc
      _ = basepointChange ρ (n + 1) (pg A e (n + 1) (pg F rfl (n + 1) a)) :=
        congrArg _ hc.symm
      _ = pg A rfl (n + 1) (basepointChange δ (n + 1) (pg F rfl (n + 1) a)) :=
        basepointChange_map' A e rfl δ _ _
      _ = _ := (congrArg (pg A rfl (n + 1)) (h a)).trans
        ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom A rfl).map_pow a c)
  have hb := RelativeCategoryHammocks.realAdjoint_base E 0
  have hinj (α : Path (E.rb 1) (E.rb 1)) (hα : A (E.rb 0) = α) :
      Function.Injective (pg A hα (n + 1)) := by
    subst α
    have hzero := (hE 0).2 n (E.rb 0)
    rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.homotopyGroupMap_eq_sffc] at hzero
    exact hzero.injective
  apply hinj _ hb
  have hcomm := StableAdams.ArithmeticFractureSquare.SerreLocal.mapHom_comp_eq A F P A sq (rl_pt f 0) hb hb
    (pathPost_refl (rl f 1) (rl_pt f 1)) v
  exact hcomm.trans ((pathPost_pow_of_return (rl f 1) (rl_pt f 1) (A x) ρ n c hdet
    (pg A hb (n + 1) v)).trans ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom A hb).map_pow v c).symm)

/-- A detected scalar on the zero level of an Ω-spectrum is the scalar on the sequential stable group. -/
theorem omegaStablePow_of_path {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum) (f : E ⟶ E)
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (E.E 0))) (δ : Path (rl f 0 x) x) (k c : ℕ)
    (h : ∀ w, basepointChange δ (k + 2) (pg (rl f 0) rfl (k + 2) w) = w ^ c)
    (y : E.stableHomotopyGroup ((k : ℤ) + 2)) :
    stableHomotopyGroupMap f ((k : ℤ) + 2) y = c • y := by
  let d : ℤ := (k : ℤ) + 2
  have hn : stableN0 d + 0 = 0 := stableN0_add_two k
  have hs : stableS0 d + 0 = k := by unfold d stableS0 stableN0; omega
  have hsucc (j : ℕ) : Function.Bijective ((E.stableDiagram d).map (homOfLE (Nat.le_succ j))) := by
    rw [stableDiagram_map_succ]
    exact RelativeCategoryHammocks.bijective_suspMap hE _ _
  let ι₀ := Limits.colimit.ι (E.stableDiagram d) 0
  obtain ⟨v, rfl⟩ := (RelativeCategoryHammocks.bijective_colimit_ι _
    (RelativeCategoryHammocks.bijective_map_of_succ _ hsucc) 0).surjective y
  have hnat := ConcreteCategory.congr_hom (Limits.ι_colimMap (stableDiagramMap f d) 0) v
  change stableHomotopyGroupMap f d (ι₀ v) = c • ι₀ v
  rw [← map_nsmul]
  refine hnat.trans (congrArg ι₀ ?_)
  change (levelHom f (stableN0 d + 0) (stableS0 d + 0)).toAdditive v = c • v
  have H (l s : ℕ) (hl : l = 0) (ht : s = k)
      (w : Additive (HomotopyGroup (Fin (s + 2)) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E l))) (E.rb l))) :
      (levelHom f l s).toAdditive w = c • w := by
    subst l
    subst s
    exact congrArg Additive.ofMul (omegaZero_pow_of_return hE f x δ (k + 1) c h (Additive.toMul w))
  exact H _ _ hn hs v

private abbrev R {K T : SSet.{1}} (f : K ⟶ T) := (SSet.toTop.map f).hom
private abbrev j (m : ℕ) := StableAdams.AlgebraicPermutativeCategories.RankLocal.vecOne m

/-- The marked power on a unary section descends along the actual completed entrance. -/
theorem qZeroPow_of_unary (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (m k c : ℕ) (hk : k + 2 ≤ 2 * m)
    (x : SSet.toTop.obj _) (δ : Path (R (placMarkedUnaryZeroAdams p q (j m)) x) x)
    (h : ∀ w, basepointChange δ (k + 2)
      (pg (R (placMarkedUnaryZeroAdams p q (j m))) rfl (k + 2) w) = w ^ c) :
    let i := R (placMarkedUnaryZero_toQZero p q (j m))
    let f := Spectrum.qFunctor.map (fractureAdamsOperation p q)
    ∃ ρ : Path (rl f 0 (i x)) (i x), ∀ w,
      basepointChange ρ (k + 2) (pg (rl f 0) rfl (k + 2) w) = w ^ c := by
  let A := placMarkedUnaryZeroAdams p q (j m)
  let i := placMarkedUnaryZero_toQZero p q (j m)
  let g := PtSSet.toSSet.map ((Spectrum.qFunctor.map (fractureAdamsOperation p q)).f 0)
  have sq : (R i).comp (R A) = (R g).comp (R i) := by
    have e := congrArg SSet.toTop.map (placMarkedUnaryZero_toQZero_adams p q (j m))
    rw [Functor.map_comp, Functor.map_comp] at e
    exact congrArg TopCat.Hom.hom e
  exact power_of_entrance (R A) (R g) (R i) sq (k + 1) c δ
    (placMarkedUnaryZero_toQZero_surjective p q hpq m k hk x) h

/-- A unary power in the stable range gives the same power on the actual marked stable group. -/
theorem placMarkedAdams_stablePow_of_unary (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (m k c : ℕ) (hk : k + 2 ≤ 2 * m)
    (h : let g := R (placMarkedUnaryZeroAdams p q (j m))
      ∀ x (δ : Path (g x) x) (w : HomotopyGroup (Fin (k + 2)) _ x),
        basepointChange δ (k + 2) (pg g rfl (k + 2) w) = w ^ c)
    (y : ((reedyZeroSection (arithmeticFractureBGL p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
      (etaleBaseVertex p))).nabla.stableHomotopyGroup ((k : ℤ) + 2))) :
    stableHomotopyGroupMap (fractureAdamsOperation p q) ((k : ℤ) + 2) y = c • y := by
  let g := R (placMarkedUnaryZeroAdams p q (j m))
  let A := arithmeticFractureBGL p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  let J := j m
  have hs : SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec 1 J).obj (zeroRS 1))) :=
    (section_simplyConnected_iff (weaklyEquivalent_afsKapAn_plTop_marked p q hpq) 1 J (zeroRS 1)).mpr
      (plTop_section_simplyConnected p analyticBaseVertex J (zeroRS 1))
  let _ : SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec 1 J).obj (zeroRS 1))) :=
    (section_simplyConnected_iff (.rel _ _ ⟨ηR.app A, isEquiv_ηR A⟩) 1 J (zeroRS 1)).mp hs
  obtain ⟨x⟩ : Nonempty (SSet.toTop.obj (((RF.obj A).X.sec 1 J).obj (zeroRS 1))) := inferInstance
  let δ := PathConnectedSpace.somePath (g x) x
  obtain ⟨ρ, hρ⟩ := qZeroPow_of_unary p q hpq m k c hk x δ (h x δ)
  let e := fractureAdamsOperation p q
  let d : ℤ := (k : ℤ) + 2
  let u := qUnitNat.app (reedyZeroSection A).nabla
  let y' := stableHomotopyGroupMap u d y
  have hQ := omegaStablePow_of_path (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy _).2
    (qFunctor.map e) _ ρ k c hρ y'
  have hu := OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom (reedyZeroSection A).nabla
  have : IsIso (stableHomotopyGroupMap u d) := hu d
  have hnat := qUnitNat.naturality e
  change e ≫ u = u ≫ qFunctor.map e at hnat
  have hsm := congrArg (fun t => stableHomotopyGroupMap t d) hnat
  rw [stableHomotopyGroupMap_comp, stableHomotopyGroupMap_comp] at hsm
  apply (ConcreteCategory.bijective_of_isIso (stableHomotopyGroupMap u d)).injective
  rw [map_nsmul]
  exact (ConcreteCategory.congr_hom hsm y).trans hQ

end StableAdams.PLocalStableAdamsConjecture
