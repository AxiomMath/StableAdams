module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.NormalizedHomology
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.UnitHomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial AlgebraicTopology StableAdams.GammaSpaceHomotopyTheory
open TauCeti
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
open scoped Topology.Homotopy Topology

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

private theorem low_homotopy_subsingleton {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) : ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) X x) := by
  intro k hk
  interval_cases k
  · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).subsingleton_congr.mpr inferInstance
  · exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected x

/-- In the first possible positive homotopy degree, an injection on homotopy
induces an injection on homology with flat coefficients. -/
theorem mono_homology_of_pi_injective (R : Type u) [CommRing R] [Module.Flat ℤ R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hY : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y (f x)))
    (hπ : Function.Injective (HomotopyGroup.map (N := Fin (n + 2)) f
      (rfl : f x = f x))) :
    Mono (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of R R) (n + 2)) := by
  let φ := (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (n + 2)) f
    (rfl : f x = f x))).toIntLinearMap
  have hφ : Function.Injective φ := by
    intro a b hab
    exact Additive.toMul.injective (hπ (congrArg Additive.toMul hab))
  have ht := Module.Flat.lTensor_preserves_injective_linearMap (M := R) φ hφ
  have hc : Function.Injective (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (n + 2)).hom := by
    intro a b hab
    obtain ⟨s, rfl⟩ := Killing.hurewiczR_surjective R (n := n) hX a
    obtain ⟨t, rfl⟩ := Killing.hurewiczR_surjective R (n := n) hX b
    apply congrArg (hurewiczR R x n)
    apply ht
    apply (Killing.hurewiczR_bijective R (n := n) hY).1
    exact (Killing.hurewiczR_naturality R f rfl s).symm.trans
      (hab.trans (Killing.hurewiczR_naturality R f rfl t))
  have : Mono (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (n + 2)) :=
    (ModuleCat.mono_iff_injective _).2 hc
  have he := singularCubicalHomologyIso_hom_naturality (k := R) (TopCat.ofHom f) (n + 2)
  have : Mono (HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom f)) (n + 2) ≫
      (singularCubicalHomologyIso R (TopCat.of Y) (n + 2)).hom) := by
    rw [he]
    infer_instance
  exact mono_of_mono (HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom f)) (n + 2))
    (singularCubicalHomologyIso R (TopCat.of Y) (n + 2)).hom

theorem mono_normalizedHomology_of_pi_injective
    (R : Type u) [CommRing R] [Module.Flat ℤ R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hY : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y (f x)))
    (hπ : Function.Injective (HomotopyGroup.map (N := Fin (n + 2)) f
      (rfl : f x = f x))) :
    Mono (nH R (n + 2) (TopCat.toSSet.map (TopCat.ofHom f))) := by
  have := mono_homology_of_pi_injective R f x n hX hY hπ
  rw [ProConvergence.nH_eq_conj]
  infer_instance

/-- A torsion-free higher homotopy group injects under the actual rational unit. -/
theorem rationalUnit_pi_injective (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (n : ℕ)
    (htf : ∀ (s : ℤ), s ≠ 0 →
      ∀ a : Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj K) (realPt K x)),
        s • a = 0 → a = 0) :
    Function.Injective (HomotopyGroup.map (N := Fin (n + 2)) (aU K)
      (rfl : aU K (realPt K x) = aU K (realPt K x))) := by
  let _ := kanComplex_ratCompletion K x
  let _ : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  obtain ⟨ψ, hψ⟩ := realTensor (R := ℚ) (ratCompletionUnit K) x n (ratPi K x h0 h1 n)
  let φ := MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (n + 2))
    (aU K) (rfl : aU K (realPt K x) = aU K (realPt K x)))
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).2
    intro a ha
    obtain ⟨s, hs, hsa⟩ := (StableAdams.ArithmeticFractureSquare.SerreLocal.torsion_of_tensorEquiv
      (nonZeroDivisors ℤ) ℚ φ ψ hψ).1 a ha
    exact htf s (nonZeroDivisors.ne_zero hs) a hsa
  intro a b hab
  apply Additive.ofMul.injective
  apply hi
  change Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (aU K) rfl a) =
    Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (aU K) rfl b)
  exact congrArg Additive.ofMul (by
    simpa only [StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison.map_eq_sffc01] using hab)

/-- Rational completion preserves the vanishing homotopy groups below
the first possible positive degree, at the actual image of the basepoint. -/
theorem rationalUnit_lowerHomotopy_subsingleton (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) (SSet.toTop.obj K) (realPt K x))) :
    ∀ k < n + 2, Subsingleton
      (HomotopyGroup (Fin k) (SSet.toTop.obj (ratCompletionFunctor.obj K)) (aU K (realPt K x))) := by
  let _ := kanComplex_ratCompletion K x
  let _ : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  obtain ⟨q0, q1, -⟩ := ratCompletion_simplyConnected_rational K x
    (reducedHomology_vanish_of_simplyConnected K x h0 h1)
  let : SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj K)) :=
    simplyConnectedSpace_realization ((ratCompletionUnit K).app _ x) q0 (q1 _)
  intro k hk
  by_cases h : k < 2
  · exact low_homotopy_subsingleton (aU K (realPt K x)) k h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨e, -⟩ := realTensor (R := ℚ) (ratCompletionUnit K) x j (ratPi K x h0 h1 j)
  let : Subsingleton (Additive (HomotopyGroup (Fin (j + 2)) (SSet.toTop.obj K) (realPt K x))) :=
    hX _ hk
  exact e.symm.injective.subsingleton

/-- The rational unit is injective on homology with flat coefficients
in the first possible positive degree when the corresponding homotopy
group is torsion free. -/
theorem rationalUnit_normalizedHomology_mono (R : Type u) [CommRing R] [Module.Flat ℤ R]
    (K : SSet.{u}) [SSet.KanComplex K] (x : K _⦋0⦌)
    (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) (SSet.toTop.obj K) (realPt K x)))
    (htf : ∀ (s : ℤ), s ≠ 0 →
      ∀ a : Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj K) (realPt K x)),
        s • a = 0 → a = 0) :
    Mono (nH R (n + 2) (TopCat.toSSet.map (TopCat.ofHom (aU K)))) :=
  mono_normalizedHomology_of_pi_injective R (aU K) (realPt K x) n hX
    (rationalUnit_lowerHomotopy_subsingleton K x h0 h1 n hX)
    (rationalUnit_pi_injective K x h0 h1 n htf)

end StableAdams.RankOneFiberDegree
