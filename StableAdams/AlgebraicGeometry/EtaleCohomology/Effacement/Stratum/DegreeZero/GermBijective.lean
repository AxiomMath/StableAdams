/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocallyConstant
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.LocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.SerreLocusRestriction
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Germ
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sheaf-level germ bijectivity over a Serre locus, degree zero

This file proves germ bijectivity for actual sheaves of the Leray machinery (`OSh`, `oPush`, the
constant sheaf `kX`):

* `germ_bijective_of_stalk_bijective` (generic): germ bijectivity of a sheaf `G` on an open `V` transfers to `F`
  along any sheaf morphism `F ⟶ G` that is bijective on stalks at the points of `V`. It uses Mathlib's
  `app_bijective_of_stalkFunctor_map_bijective`. This is how the pullback `i'^*(σ_* k)` inherits it.
* `serreOn_restrict_bijective'`, `K_res_bijective'`, **`push_germ_bijective'`**: germ bijectivity over an arbitrary base `Y`. For `π : AffPt B → Y` a Serre fibration over `D`, and `K ≅ k`,
  the germ maps of the actual sheaf `π_* K` are bijective on every contractible open `V ⊆ D` at every point of `V`
  that has a basis of contractible neighbourhoods inside `D`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology MvPolynomial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling
  StableAdams.AlgebraicPermutativeCategories.AffPt StableAdams.ArithmeticFractureSquare.Serre StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section transfer

variable {X : TopCat.{0}} {F G : OSh X} (φ : F ⟶ G)

/-- **Germ bijectivity transfers along a stalkwise bijective sheaf morphism.** -/
theorem germ_bijective_of_stalk_bijective (V : Opens X)
    (hst : ∀ x ∈ V, Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom))
    (x : X) (hx : x ∈ V)
    (hG : Function.Bijective (TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) G) V x hx)) :
    Function.Bijective (TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) F) V x hx) := by
  have happ : Function.Bijective (φ.hom.app (op V)) :=
    TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective (C := AddCommGrpCat.{0}) φ V hst
  have hsq : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom ∘
      TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) F) V x hx =
      TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) G) V x hx ∘ φ.hom.app (op V) := by
    funext s
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx φ.hom s
  have h1 : Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom ∘
      TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) F) V x hx) := by
    rw [hsq]; exact hG.comp happ
  exact (Function.Bijective.of_comp_iff' (hst x hx) _).1 h1

end transfer

section general

variable (k : Type) [Field k] {Ps Y : TopCat.{0}} (σ : Ps ⟶ Y) {D : Set Y}
  (hS : IsSerreFibration (⟨D.restrictPreimage σ, σ.hom.continuous.restrictPreimage⟩ : C(σ ⁻¹' D, D)))

include hS in
/-- Restriction between nested contractible subsets of a Serre locus is bijective, over an arbitrary base. -/
theorem serreOn_restrict_bijective' {N N' : Set Y} (hND : N ⊆ D) (hN' : N' ⊆ N) [ContractibleSpace N]
    [ContractibleSpace N'] {w : Y} (hw : w ∈ N') (n : ℕ) :
    Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ hN')) n) := by
  have hb := serreOn_fibre_bijective' σ k n hS N hND (hN' hw)
  have hb' := serreOn_fibre_bijective' σ k n hS N' (hN'.trans hND) hw
  have heq : dirIncl σ (Set.singleton_subset_iff.2 (hN' hw)) =
      dirIncl σ (Set.singleton_subset_iff.2 hw) ≫ dirIncl σ hN' := rfl
  rw [heq, Functor.map_comp, ConstCoh.Hmap_comp] at hb
  exact (Function.Bijective.of_comp_iff' hb' _).1 hb

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (π : TopCat.of (AffPt B) ⟶ Y)
  (hSπ : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
  (K : OSh (TopCat.of (AffPt B))) (ι : K ≅ kX k B)

include hSπ ι in
/-- **Restriction of `K`-sections between nested contractible preimages of a Serre locus is bijective**, over an
arbitrary base. -/
theorem K_res_bijective' {W N : Opens Y} (hND : (N : Set Y) ⊆ D) (hWN : W ≤ N)
    [ContractibleSpace (N : Set Y)] [ContractibleSpace (W : Set Y)] {w : Y} (hw : w ∈ W) :
    Function.Bijective (K.obj.map (homOfLE ((Opens.map π).monotone hWN)).op) := by
  refine iso_res_bijective K ι _ ?_
  exact (res_bijective_iff_extRes (kX k B) _).2
    ((extRes_kX_bijective_iff k _ 0).2 (serreOn_restrict_bijective' k π hSπ hND hWN hw 0))

include hSπ ι in
/-- **Germ maps of the actual sheaf `π_* K` are bijective over a contractible open of a Serre locus**, at every point
with a contractible basis inside the locus, over an arbitrary base. -/
theorem push_germ_bijective' (V : Opens Y) (hVD : (V : Set Y) ⊆ D) [ContractibleSpace (V : Set Y)] (y : Y)
    (hy : y ∈ V) (hbasis : ∀ W : Opens Y, y ∈ W → ∃ V' : Opens Y, y ∈ V' ∧ V' ≤ W ∧ (V' : Set Y) ⊆ D ∧
      ContractibleSpace (V' : Set Y)) :
    Function.Bijective (TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0}) ((oPush π).obj K))
      V y hy) := by
  refine germ_comp_bijective ((oPush π).obj K).obj V (AddMonoidHom.id _) y hy ?_ ?_
  · rintro c ⟨W, h, hyW, h0⟩
    obtain ⟨B', hyB, hBW, hBD, hc⟩ := hbasis W hyW
    have hBV : B' ≤ V := hBW.trans h
    have hb := K_res_bijective' k π hSπ K ι hVD hBV hyB
    apply hb.1
    have key : ((oPush π).obj K).obj.map (homOfLE hBV).op c = 0 := by
      have e : ((oPush π).obj K).obj.map (homOfLE hBV).op c =
          ((oPush π).obj K).obj.map (homOfLE hBW).op (((oPush π).obj K).obj.map (homOfLE h).op c) :=
        presheaf_map_trans ((oPush π).obj K).obj hBW h c
      rw [e, show ((oPush π).obj K).obj.map (homOfLE h).op c = 0 from h0, map_zero]
    exact key.trans (map_zero _).symm
  · intro W hyW r
    obtain ⟨B', hyB, hBWV, hBD, hc⟩ := hbasis (W ⊓ V) ⟨hyW, hy⟩
    have hBW : B' ≤ W := hBWV.trans inf_le_left
    have hBV : B' ≤ V := hBWV.trans inf_le_right
    obtain ⟨c, hc'⟩ := (K_res_bijective' k π hSπ K ι hVD hBV hyB).2
      (((oPush π).obj K).obj.map (homOfLE hBW).op r)
    exact ⟨c, _, hBW, hBV, hyB, hc'.symm⟩

end general

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
