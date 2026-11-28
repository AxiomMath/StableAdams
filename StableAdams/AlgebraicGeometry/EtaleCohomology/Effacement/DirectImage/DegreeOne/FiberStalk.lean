/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPoints
public import StableAdams.Topology.Sheaves.Leray.R1AbelianSheaf
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ComplexPoints
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.StalkInjective
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.ProperBaseChange
import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPointsRestriction
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.GoodLocusPoint
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The germs of the actual `R¹ σ_* k` at every base point are the fibre cohomology

Let `σ = curveSigma G'` be the projection of a finite curve family in Noether position.
`fibreStalkMap_bijective` shows that the stalks of the singular direct-image presheaf are the cohomology of the
fibres, at every base point including the bad ones. Here this is transported to the actual sheaf
`genR σ k = R¹ σ_* k` of the Leray machinery, with no Serre hypothesis, so also over `{δ = 0}`:

* `fibreClass U hb c ∈ H¹(σ⁻¹{b}; k)`: the fibre restriction of `c ∈ Ext¹(ℤ_{σ⁻¹U}, k)` (through
  `affPtConstExtEquivSucc`); `fibreClass_extRes`: it is compatible with restriction;
* **`germ_genClassToR_eq_zero_iff`**: the germ at `b` of the `R¹`-class of `c` vanishes iff its fibre class does;
* **`fibreClass_surjective`**: every class of `H¹(σ⁻¹{b}; k)` is the fibre class of some `c` near `b`.

Together with `genClassToR_locally_surjective` (every germ is the germ of some class), this is the actual
identification `(R¹ σ_* k)_b ≅ H¹(σ⁻¹{b}; k)` at all base points. It is the relative comparison input for the
analysis of `R¹ σ_* k` over the bad locus `{δ = 0}`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry MvPolynomial
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {m : ℕ}
  (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

/-- **The fibre class** of `c ∈ Ext¹(ℤ_{σ⁻¹U}, k)` at `b ∈ U`. -/
def fibreClass (U : Opens (TopCat.of (Fin m → ℂ))) {b : Fin m → ℂ} (hb : b ∈ U)
    (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj U)) (kX k A) (0 + 1)) :
    ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (curveSigma G' ⁻¹' ({b} : Set (Fin m → ℂ))))) (0 + 1) :=
  ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G') (Set.singleton_subset_iff.2 hb))) (0 + 1)
    (affPtConstExtEquivSucc k ((Opens.map (curveSigma G')).obj U) 0 c)

/-- **Fibre classes are compatible with restriction.** -/
lemma fibreClass_extRes {W U : Opens (TopCat.of (Fin m → ℂ))} (h : W ≤ U) {b : Fin m → ℂ} (hb : b ∈ W)
    (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj U)) (kX k A) (0 + 1)) :
    fibreClass k G' W hb (extRes ((Opens.map (curveSigma G')).monotone h) c) = fibreClass k G' U (h hb) c := by
  have e1 : affPtConstExtEquivSucc k ((Opens.map (curveSigma G')).obj W) 0
      (extRes ((Opens.map (curveSigma G')).monotone h) c) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp (homOfLE ((Opens.map (curveSigma G')).monotone h)))) (0 + 1)
        (affPtConstExtEquivSucc k ((Opens.map (curveSigma G')).obj U) 0 c) :=
    affPtConstExtEquivSucc_natural k (homOfLE ((Opens.map (curveSigma G')).monotone h)) 0 c
  exact (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G') (Set.singleton_subset_iff.2 hb)))
    (0 + 1)) e1).trans (hmap_map_comp k _ _ _ _).symm

variable {G'} {H : MvPolynomial (Fin (m + 1)) ℂ}

set_option maxHeartbeats 1600000 in
/-- **The `R¹`-germ of a class vanishes iff its fibre class does**, at every base point. -/
theorem germ_genClassToR_eq_zero_iff (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (U : Opens (TopCat.of (Fin m → ℂ))) {b : Fin m → ℂ} (hb : b ∈ U)
    (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj U)) (kX k A) 1) :
    TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) (genR.{0} (curveSigma G') (kX k A))) U b hb
      (genClassToR (curveSigma G') (kX k A) U c) = 0 ↔ fibreClass k G' U hb c = 0 := by
  obtain ⟨nq, qq, hq, S, lift, hS, hlift⟩ := exists_realModel (A := A)
  constructor
  · intro h0
    have h0' : TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
        (genR.{0} (curveSigma G') (kX k A))) U b hb (genClassToR (curveSigma G') (kX k A) U c) =
        TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
          (genR.{0} (curveSigma G') (kX k A))) U b hb 0 := by rw [map_zero]; exact h0
    obtain ⟨W, hbW, i, j, e⟩ := TopCat.Presheaf.germ_eq (genR.{0} (curveSigma G') (kX k A)).obj b hb hb _ _ h0'
    rw [map_zero] at e
    have hW : genClassToR (curveSigma G') (kX k A) W (extRes ((Opens.map (curveSigma G')).monotone (leOfHom i)) c) =
        0 := by
      rw [genClassToR_natural]
      exact e
    obtain ⟨W', hW'W, hbW', hc'⟩ := genClassToR_locally_injective (curveSigma G') (kX k A) W _ hW b hbW
    have e1 := fibreClass_extRes k G' hW'W hbW' (extRes ((Opens.map (curveSigma G')).monotone (leOfHom i)) c)
    have e2 := fibreClass_extRes k G' (leOfHom i) hbW c
    have e3 : fibreClass k G' W' hbW' (extRes ((Opens.map (curveSigma G')).monotone hW'W)
        (extRes ((Opens.map (curveSigma G')).monotone (leOfHom i)) c)) = 0 := by
      rw [hc']
      unfold fibreClass
      rw [map_zero]
      exact map_zero _
    exact e2.symm.trans (e1.symm.trans e3)
  · intro h0
    let s : (dirImPre (curveSigma G') k 1).obj (op U) := affPtConstExtEquivSucc k ((Opens.map (curveSigma G')).obj U) 0 c
    have hs := germ_eq_zero_of_fibre k qq hq S hS lift hlift G' hH hG' hcov 1 b U hb s h0
    have hs' : (dirImPre (curveSigma G') k 1).germ U b hb s = (dirImPre (curveSigma G') k 1).germ U b hb 0 := by
      rw [map_zero]; exact hs
    obtain ⟨W, hbW, i, j, e⟩ := TopCat.Presheaf.germ_eq (dirImPre (curveSigma G') k 1) b hb hb _ _ hs'
    rw [map_zero] at e
    have hres : extRes ((Opens.map (curveSigma G')).monotone (leOfHom i)) c = 0 := by
      apply (affPtConstExtEquivSucc k ((Opens.map (curveSigma G')).obj W) 0).injective
      rw [map_zero]
      erw [affPtConstExtEquivSucc_natural]
      exact e
    have hW : (genR.{0} (curveSigma G') (kX k A)).obj.map (homOfLE (leOfHom i)).op
        (genClassToR (curveSigma G') (kX k A) U c) = 0 := by
      rw [← genClassToR_natural, hres, map_zero]
    rw [← TopCat.Presheaf.germ_res_apply (genR.{0} (curveSigma G') (kX k A)).obj (homOfLE (leOfHom i)) b hbW]
    rw [hW, map_zero]

/-- **Every fibre class is realized near the fibre**, at every base point. -/
theorem fibreClass_surjective (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) (b : Fin m → ℂ)
    (e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (curveSigma G' ⁻¹' ({b} : Set (Fin m → ℂ))))) (0 + 1)) :
    ∃ (U : Opens (TopCat.of (Fin m → ℂ))) (hb : b ∈ U)
      (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj U)) (kX k A) (0 + 1)), fibreClass k G' U hb c = e := by
  obtain ⟨nq, qq, hq, S, lift, hS, hlift⟩ := exists_realModel (A := A)
  obtain ⟨t, ht⟩ := (fibreStalkMap_bijective k qq hq S hS lift hlift G' hH hG' hcov 1 b).2 e
  obtain ⟨U, hb, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  refine ⟨U, hb, (affPtConstExtEquivSucc k ((Opens.map (curveSigma G')).obj U) 0).symm s, ?_⟩
  unfold fibreClass
  refine (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G') (Set.singleton_subset_iff.2 hb)))
    (0 + 1)) (AddEquiv.apply_symm_apply _ s)).trans ?_
  erw [fibreStalkMap_germ] at ht
  exact ht

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
