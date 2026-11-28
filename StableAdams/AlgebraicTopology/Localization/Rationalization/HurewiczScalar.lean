module

import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.NormalizedHomologyIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare TauCeti
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SimpleRAcyclic TensorProduct
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel
open scoped Topology.Homotopy

noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

private theorem cubical_first_power {X : Type u} [TopologicalSpace X]
    (x : X) (n c : ℕ)
    (low : ∀ j < n + 2, Subsingleton (HomotopyGroup (Fin j) X x))
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin (n + 2)) X x), s • v = 0 → v = 0)
    (v w : HomotopyGroup (Fin (n + 2)) X x)
    (h : hurewiczR (ULift.{u} ℚ) x n (1 ⊗ₜ[ℤ] Additive.ofMul w) =
      c • hurewiczR (ULift.{u} ℚ) x n (1 ⊗ₜ[ℤ] Additive.ofMul v)) : w = v ^ c := by
  let R := ULift.{u} ℚ
  let A := Additive (HomotopyGroup (Fin (n + 2)) X x)
  let unit : A →ₗ[ℤ] R ⊗[ℤ] A := TensorProduct.mk ℤ R A 1
  let _ : IsLocalization (nonZeroDivisors ℤ) R :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors ℤ) ULift.algEquiv.symm
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) unit :=
    (isLocalizedModule_iff_isBaseChange _ R unit).mpr (TensorProduct.isBaseChange ℤ A R)
  have hu : Function.Injective unit := by
    apply (injective_iff_map_eq_zero unit).2
    intro a ha
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ)
      (ha.trans unit.map_zero.symm)
    exact htf s (nonZeroDivisors.ne_zero s.2) a (by simpa only [Submonoid.smul_def, smul_zero] using hs)
  apply Additive.ofMul.injective
  apply hu
  apply (Killing.hurewiczR_bijective R (n := n) low).injective
  change hurewiczR R x n (unit (Additive.ofMul w)) = hurewiczR R x n (unit (c • Additive.ofMul v))
  rw [map_nsmul, map_nsmul]
  exact h

private theorem cubical_piTwo_power {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) (c : ℕ)
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin 2) X x), s • v = 0 → v = 0)
    (v w : HomotopyGroup (Fin 2) X x)
    (h : hurewiczR (ULift.{u} ℚ) x 0 (1 ⊗ₜ[ℤ] Additive.ofMul w) =
      c • hurewiczR (ULift.{u} ℚ) x 0 (1 ⊗ₜ[ℤ] Additive.ofMul v)) : w = v ^ c := by
  apply cubical_first_power x 0 c ?_ htf v w h
  intro j hj
  interval_cases j
  · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).subsingleton_congr.mpr inferInstance
  · exact SphereDegreeGen.subsingleton_pi1_of_simplyConnected x

private theorem cubical_first_scalar {X : Type u} [TopologicalSpace X] (f : C(X,X)) (n c : ℕ)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (n + 2) = c • 𝟙 _) :
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex (ULift.{u} ℚ)).map (TopCat.ofHom f)) (n + 2) =
      c • 𝟙 _ := by
  let R := ULift.{u} ℚ
  let e := singularCubicalHomologyIso R (TopCat.of X) (n + 2)
  have hc : HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (n + 2) =
      c • 𝟙 _ := by
    apply (cancel_epi e.hom).1
    rw [← singularCubicalHomologyIso_hom_naturality]
    change HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom f)) (n + 2) = c • 𝟙 _ at h
    rw [h]
    ext y
    change e.hom.hom (c • y) = c • e.hom.hom y
    exact map_nsmul _ _ _
  exact hc

private theorem cubical_scalar {X : Type u} [TopologicalSpace X] (f : C(X,X)) (c : ℕ)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) 2 = c • 𝟙 _) :
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex (ULift.{u} ℚ)).map (TopCat.ofHom f)) 2 =
      c • 𝟙 _ :=
  cubical_first_scalar f 0 c h

private theorem hurewiczR_first_changeBase (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X]
    {x y : X} (δ : Path x y) (n : ℕ) (v : HomotopyGroup (Fin (n + 2)) X x) :
    hurewiczR R y n (1 ⊗ₜ[ℤ] Additive.ofMul (basepointChange δ (n + 2) v)) =
      hurewiczR R x n (1 ⊗ₜ[ℤ] Additive.ofMul v) := by
  induction v using Quotient.inductionOn with
  | h γ =>
    obtain ⟨L, hL⟩ := exists_isPathLift δ γ
    rw [basepointChange_mk δ γ hL, hurewiczR_tmul, hurewiczR_tmul, one_smul, one_smul]
    exact ConnectedCover.cubicalHurewicz_pathEnd R δ γ hL

private theorem hurewiczR_changeBase (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X]
    {x y : X} (δ : Path x y) (v : HomotopyGroup (Fin 2) X x) :
    hurewiczR R y 0 (1 ⊗ₜ[ℤ] Additive.ofMul (basepointChange δ 2 v)) =
      hurewiczR R x 0 (1 ⊗ₜ[ℤ] Additive.ofMul v) :=
  hurewiczR_first_changeBase R δ 0 v

/-- A return path identifies the two basepoints of an unbased self-map.
Every such path yields the same degree-two power under the stated hypotheses. -/
theorem piTwo_power_along_path_of_rational_homology_scalar {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (f : C(X,X)) (x : X) (δ : Path (f x) x) (c : ℕ)
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin 2) X x), s • v = 0 → v = 0)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) 2 = c • 𝟙 _) (v : HomotopyGroup (Fin 2) X x) :
    basepointChange δ 2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ c := by
  apply cubical_piTwo_power x c htf v
  rw [hurewiczR_changeBase]
  have hn := Killing.hurewiczR_naturality (ULift.{u} ℚ) (n := 0) f (x := x) rfl
    (1 ⊗ₜ[ℤ] Additive.ofMul v)
  rw [cubical_scalar f c h] at hn
  have hh : hurewiczR (ULift.{u} ℚ) (f x) 0 (1 ⊗ₜ[ℤ] Additive.ofMul (HomotopyGroup.map f rfl v)) =
      c • hurewiczR (ULift.{u} ℚ) x 0 (1 ⊗ₜ[ℤ] Additive.ofMul v) := hn.symm
  simp only [SimplyConnectedRComparison.map_eq_sffc01] at hh
  exact hh

/-- A rational homology scalar gives the same power on torsion-free
homotopy in the first possible positive degree, along the specified
return path. -/
theorem firstHomotopy_power_along_path_of_rational_homology_scalar
    {X : Type u} [TopologicalSpace X] (f : C(X, X)) (x : X) (δ : Path (f x) x)
    (n c : ℕ) (low : ∀ i < n + 2, Subsingleton (HomotopyGroup (Fin i) X x))
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin (n + 2)) X x),
      s • v = 0 → v = 0)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (n + 2) = c • 𝟙 _)
    (v : HomotopyGroup (Fin (n + 2)) X x) :
    basepointChange δ (n + 2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ c := by
  apply cubical_first_power x n c low htf v
  rw [hurewiczR_first_changeBase]
  have hn := Killing.hurewiczR_naturality (ULift.{u} ℚ) (n := n) f (x := x) rfl
    (1 ⊗ₜ[ℤ] Additive.ofMul v)
  rw [cubical_first_scalar f n c h] at hn
  have hh : hurewiczR (ULift.{u} ℚ) (f x) n (1 ⊗ₜ[ℤ] Additive.ofMul (HomotopyGroup.map f rfl v)) =
      c • hurewiczR (ULift.{u} ℚ) x n (1 ⊗ₜ[ℤ] Additive.ofMul v) := hn.symm
  simp only [SimplyConnectedRComparison.map_eq_sffc01] at hh
  exact hh

open StableAdams.SuspendedPowerMapDegree

/-- A rational scalar on the first homology group determines the scalar
with arbitrary coefficients if the first homotopy group is torsion free. -/
theorem firstHomology_scalar_of_rational_scalar (R : Type u) [CommRing R]
    {X : Type u} [TopologicalSpace X] (f : C(X, X)) (x : X) (δ : Path (f x) x)
    (n c : ℕ) (low : ∀ i < n + 2, Subsingleton (HomotopyGroup (Fin i) X x))
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin (n + 2)) X x),
      s • v = 0 → v = 0)
    (h : nH (ULift.{u} ℚ) (n + 2) (TopCat.toSSet.map (TopCat.ofHom f)) = c • 𝟙 _) :
    nH R (n + 2) (TopCat.toSSet.map (TopCat.ofHom f)) = c • 𝟙 _ := by
  let Q := ULift.{u} ℚ
  let d := n + 2
  let fS := TopCat.toSSet.map (TopCat.ofHom f)
  let K := TopCat.toSSet.obj (TopCat.of X)
  have hQ : SSet.homologyMap fS (ModuleCat.of Q Q) d = c • 𝟙 _ := by
    apply (cancel_mono (normalizedCoefficientHomologyIso Q K d).hom).mp
    rw [normalizedCoefficientHomologyIso_natural, h, Preadditive.nsmul_comp,
      Preadditive.comp_nsmul, Category.comp_id, Category.id_comp]
  let F := HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) d
  have hOne (a : Additive (HomotopyGroup (Fin d) X x)) :
      F (hurewiczR R x n (1 ⊗ₜ[ℤ] a)) = c • hurewiczR R x n (1 ⊗ₜ[ℤ] a) := by
    let v := Additive.toMul a
    change F (hurewiczR R x n (1 ⊗ₜ[ℤ] Additive.ofMul v)) =
      c • hurewiczR R x n (1 ⊗ₜ[ℤ] Additive.ofMul v)
    have hp := firstHomotopy_power_along_path_of_rational_homology_scalar f x δ n c low htf hQ v
    have hn := Killing.hurewiczR_naturality R (n := n) f (x := x) rfl
      (1 ⊗ₜ[ℤ] Additive.ofMul v)
    change F _ = hurewiczR R (f x) n (1 ⊗ₜ[ℤ] Additive.ofMul (HomotopyGroup.map f rfl v)) at hn
    rw [SimplyConnectedRComparison.map_eq_sffc01, ← hurewiczR_first_changeBase R δ n,
      hp] at hn
    rw [hn]
    change hurewiczR R x n (1 ⊗ₜ[ℤ] (c • Additive.ofMul v)) = _
    let T := TensorProduct.mk ℤ R (Additive (HomotopyGroup (Fin d) X x)) 1
    have hT := map_nsmul T c (Additive.ofMul v)
    rw [show (1 : R) ⊗ₜ[ℤ] (c • Additive.ofMul v) = c • ((1 : R) ⊗ₜ[ℤ] Additive.ofMul v) from hT,
      map_nsmul]
  have hC : F = c • 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨t, rfl⟩ := Killing.hurewiczR_surjective R (n := n) low a
    change F (hurewiczR R x n t) = c • hurewiczR R x n t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul r v =>
      have hR : hurewiczR R x n (r ⊗ₜ[ℤ] v) = r • hurewiczR R x n (1 ⊗ₜ[ℤ] v) := by
        rw [hurewiczR_tmul, hurewiczR_tmul, one_smul]
      rw [hR, map_smul, hOne v, smul_comm]
    | add s t hs ht => rw [map_add, map_add, hs, ht, nsmul_add]
  have hs : HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom f)) d =
      c • 𝟙 (((singularChains R).obj (TopCat.of X)).homology d) := by
    let e := singularCubicalHomologyIso R (TopCat.of X) d
    apply (cancel_mono e.hom).mp
    rw [singularCubicalHomologyIso_hom_naturality]
    change e.hom ≫ F = _
    rw [hC, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.comp_id, Category.id_comp]
  exact normalized_homology_scalar R fS d c hs

end StableAdams.RankOneFiberDegree
