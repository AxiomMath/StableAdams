/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.Topology.Sheaves.SingularCohomology.DegreeZero
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.LocalSystem
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ComplexPoints
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.StalkInjective
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.ProperBaseChange
import StableAdams.Topology.Sheaves.SingularCohomology.DegreeZeroRestriction
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.GoodLocusPoint
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The germs of the actual `σ_* k` at every base point are the fibre `H⁰`

The degree-zero companion of `germ_genClassToR_eq_zero_iff`. Let `σ = curveSigma G'` be the projection of a finite curve family in Noether
position. `fibreStalkMap_bijective` (with `n = 0`) is transported to the actual sheaf `σ_* k`
(`pushK σ (kX k A)`, the `E₂^{•,0}` row of the Leray machinery), with no Serre hypothesis, so also over `{δ = 0}`:

* `pushFibreClass U hb s ∈ H⁰(σ⁻¹{b}; k)`: the fibre restriction of a section `s` of `σ_* k` over `U`, through `secExt` and `affPtConstExtEquivZero`; `pushFibreClass_res`: it is compatible with restriction;
* **`push_germ_eq_zero_iff`**: the germ of `s` at `b` vanishes iff its fibre class does;
* **`pushFibreClass_surjective`**: every class of `H⁰(σ⁻¹{b}; k)` is the fibre class of a section near `b`.

So `(σ_* k)_b ≅ H⁰(σ⁻¹{b}; k)` at every base point. With `germ_genClassToR_eq_zero_iff` and `fibreClass_surjective`, both rows of the Leray sequence are described by
fibre cohomology over the bad locus.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry MvPolynomial
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {m : ℕ}
  (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

omit [Algebra.FiniteType ℂ A] in
lemma secExt_zero {X : TopCat.{0}} (F : OSh X) (U : Opens X) : secExt F U 0 = 0 := by
  change Ext.mk₀ ((secEquiv U F).symm 0) = 0
  rw [map_zero, Ext.mk₀_zero]

/-- The singular class of a section of `σ_* k` over `U`. -/
abbrev pushSing (U : Opens (TopCat.of (Fin m → ℂ))) (s : (pushK (curveSigma G') (kX k A)).obj.obj (op U)) :
    ConstCoh.H k (TopCat.toSSet.obj (TopCat.of ((Opens.map (curveSigma G')).obj U))) 0 :=
  affPtConstExtEquivZero k ((Opens.map (curveSigma G')).obj U) (secExt (kX k A) ((Opens.map (curveSigma G')).obj U) s)

/-- **The fibre class** of a section `s` of `σ_* k` over `U` at `b ∈ U`. -/
def pushFibreClass (U : Opens (TopCat.of (Fin m → ℂ))) {b : Fin m → ℂ} (hb : b ∈ U)
    (s : (pushK (curveSigma G') (kX k A)).obj.obj (op U)) :
    ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (curveSigma G' ⁻¹' ({b} : Set (Fin m → ℂ))))) 0 :=
  ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G') (Set.singleton_subset_iff.2 hb))) 0
    (pushSing k G' U s)

/-- The singular class of a restricted section is the restricted singular class. -/
lemma pushSing_res {W U : Opens (TopCat.of (Fin m → ℂ))} (h : W ≤ U)
    (s : (pushK (curveSigma G') (kX k A)).obj.obj (op U)) :
    pushSing k G' W ((pushK (curveSigma G') (kX k A)).obj.map (homOfLE h).op s) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp (homOfLE ((Opens.map (curveSigma G')).monotone h)))) 0
        (pushSing k G' U s) := by
  have e1 := extRes_secExt (kX k A) ((Opens.map (curveSigma G')).monotone h) s
  have e2 := affPtConstExtEquivZero_natural k (homOfLE ((Opens.map (curveSigma G')).monotone h))
    (secExt (kX k A) ((Opens.map (curveSigma G')).obj U) s)
  exact (congrArg (affPtConstExtEquivZero k ((Opens.map (curveSigma G')).obj W)) e1.symm).trans e2

/-- **Fibre classes are compatible with restriction.** -/
lemma pushFibreClass_res {W U : Opens (TopCat.of (Fin m → ℂ))} (h : W ≤ U) {b : Fin m → ℂ} (hb : b ∈ W)
    (s : (pushK (curveSigma G') (kX k A)).obj.obj (op U)) :
    pushFibreClass k G' W hb ((pushK (curveSigma G') (kX k A)).obj.map (homOfLE h).op s) =
      pushFibreClass k G' U (h hb) s :=
  (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G') (Set.singleton_subset_iff.2 hb))) 0)
    (pushSing_res k G' h s)).trans (hmap_map_comp k _ _ _ _).symm

variable {G'} {H : MvPolynomial (Fin (m + 1)) ℂ}

set_option maxHeartbeats 1600000 in
/-- **The germ of a section of `σ_* k` vanishes iff its fibre class does**, at every base point. -/
theorem push_germ_eq_zero_iff (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (U : Opens (TopCat.of (Fin m → ℂ))) {b : Fin m → ℂ} (hb : b ∈ U)
    (s : (pushK (curveSigma G') (kX k A)).obj.obj (op U)) :
    TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) (pushK (curveSigma G') (kX k A))) U b hb s = 0 ↔
      pushFibreClass k G' U hb s = 0 := by
  obtain ⟨nq, qq, hq, S, lift, hS, hlift⟩ := exists_realModel (A := A)
  constructor
  · intro h0
    have h0' : TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
        (pushK (curveSigma G') (kX k A))) U b hb s =
        TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
          (pushK (curveSigma G') (kX k A))) U b hb 0 := by rw [map_zero]; exact h0
    obtain ⟨W, hbW, i, j, e⟩ := TopCat.Presheaf.germ_eq (pushK (curveSigma G') (kX k A)).obj b hb hb _ _ h0'
    rw [map_zero] at e
    have e1 := pushFibreClass_res k G' (leOfHom i) hbW s
    have e3 : pushFibreClass k G' W hbW ((pushK (curveSigma G') (kX k A)).obj.map (homOfLE (leOfHom i)).op s) = 0 := by
      have hz : (pushK (curveSigma G') (kX k A)).obj.map (homOfLE (leOfHom i)).op s = 0 := e
      rw [hz]
      unfold pushFibreClass pushSing
      refine (congrArg (fun x => ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G')
        (Set.singleton_subset_iff.2 hbW))) 0 (affPtConstExtEquivZero k ((Opens.map (curveSigma G')).obj W) x))
        (secExt_zero (kX k A) ((Opens.map (curveSigma G')).obj W))).trans ?_
      rw [map_zero]
      exact map_zero _
    exact e1.symm.trans e3
  · intro h0
    let s' : (dirImPre (curveSigma G') k 0).obj (op U) := pushSing k G' U s
    have hs := germ_eq_zero_of_fibre k qq hq S hS lift hlift G' hH hG' hcov 0 b U hb s' h0
    have hs' : (dirImPre (curveSigma G') k 0).germ U b hb s' = (dirImPre (curveSigma G') k 0).germ U b hb 0 := by
      rw [map_zero]; exact hs
    obtain ⟨W, hbW, i, j, e⟩ := TopCat.Presheaf.germ_eq (dirImPre (curveSigma G') k 0) b hb hb _ _ hs'
    rw [map_zero] at e
    have hres : (pushK (curveSigma G') (kX k A)).obj.map (homOfLE (leOfHom i)).op s = 0 := by
      apply (secExt (kX k A) ((Opens.map (curveSigma G')).obj W)).injective
      apply (affPtConstExtEquivZero k ((Opens.map (curveSigma G')).obj W)).injective
      have e2 := pushSing_res k G' (leOfHom i) s
      refine e2.trans (e.trans ?_)
      exact ((congrArg (affPtConstExtEquivZero k ((Opens.map (curveSigma G')).obj W))
        (secExt_zero (kX k A) ((Opens.map (curveSigma G')).obj W))).trans (map_zero _)).symm
    rw [← TopCat.Presheaf.germ_res_apply (pushK (curveSigma G') (kX k A)).obj (homOfLE (leOfHom i)) b hbW]
    rw [hres, map_zero]

/-- **Every fibre `H⁰`-class is realized by a section near the fibre**, at every base point. -/
theorem pushFibreClass_surjective (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) (b : Fin m → ℂ)
    (e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (curveSigma G' ⁻¹' ({b} : Set (Fin m → ℂ))))) 0) :
    ∃ (U : Opens (TopCat.of (Fin m → ℂ))) (hb : b ∈ U) (s : (pushK (curveSigma G') (kX k A)).obj.obj (op U)),
      pushFibreClass k G' U hb s = e := by
  obtain ⟨nq, qq, hq, S, lift, hS, hlift⟩ := exists_realModel (A := A)
  obtain ⟨t, ht⟩ := (fibreStalkMap_bijective k qq hq S hS lift hlift G' hH hG' hcov 0 b).2 e
  obtain ⟨U, hb, s', rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  refine ⟨U, hb, (secExt (kX k A) ((Opens.map (curveSigma G')).obj U)).symm
    ((affPtConstExtEquivZero k ((Opens.map (curveSigma G')).obj U)).symm s'), ?_⟩
  unfold pushFibreClass pushSing
  refine (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G') (Set.singleton_subset_iff.2 hb))) 0)
    ((congrArg (affPtConstExtEquivZero k ((Opens.map (curveSigma G')).obj U))
      (Equiv.apply_symm_apply _ _)).trans (AddEquiv.apply_symm_apply _ s'))).trans ?_
  erw [fibreStalkMap_germ] at ht
  exact ht

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
