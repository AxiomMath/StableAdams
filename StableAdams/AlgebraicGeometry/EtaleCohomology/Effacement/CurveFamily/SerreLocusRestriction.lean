/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import Mathlib.RingTheory.FiniteType
public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisConnecting
public import StableAdams.Topology.Sheaves.SingularCohomology.CochainPresheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.FiberCohomologyLocalSystem
import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPointsRestriction
import StableAdams.Topology.Sheaves.SingularCohomology.DegreeZeroRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of constant-coefficient cohomology over a Serre locus

* `serreOn_fibre_bijective`, `serreOn_restrict_bijective`: over a contractible subset `N` of a Serre
  locus `D` of `π : X ⟶ ℂ^m`, restriction to a fibre, and between nested contractible subsets, is bijective on
  singular cohomology in every degree.
* **`extRes_kX_bijective_iff`**: on the actual point space, restriction of sheaf cohomology of the constant sheaf `k`
  between opens `V ≤ U` is bijective in degree `n` iff singular restriction is (the degree-zero and
  positive-degree comparisons with their naturality).
* **`extRes_kX_bijective_of_serre`**: for `π : AffPt A ⟶ ℂ^m` Serre over `D` and contractible opens `W ≤ N` of `ℂ^m`
  inside `D` with `W` nonempty, restriction `H^n(π⁻¹N; k) ⟶ H^n(π⁻¹W; k)` of sheaf cohomology is bijective in every
  degree.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {X : TopCat.{0}} {m : ℕ} (π : X ⟶ TopCat.of (Fin m → ℂ)) {D : Set (Fin m → ℂ)}
  (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))

include hS in
/-- **Over a contractible subset of a Serre locus, fibre restriction is a cohomology isomorphism.** -/
theorem serreOn_fibre_bijective (N : Set (Fin m → ℂ)) (hND : N ⊆ D) [ContractibleSpace N] {w : Fin m → ℂ}
    (hw : w ∈ N) (n : ℕ) :
    Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl π (Set.singleton_subset_iff.2 hw))) n) := by
  let p : C(π ⁻¹' D, D) := ⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩
  let N' : Set D := Subtype.val ⁻¹' N
  let eN : N' ≃ₜ N :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hND y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : ContractibleSpace N' := eN.contractibleSpace
  have hw' : (⟨w, hND hw⟩ : D) ∈ N' := hw
  have hb := Hmap_bijective_fibIncl p k hS N' hw' n
  let α := TopCat.isoOfHomeo (X := TopCat.of (p ⁻¹' N')) (Y := TopCat.of (π ⁻¹' N : Set X))
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hND y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let β := TopCat.isoOfHomeo (X := TopCat.of (fiber p ⟨w, hND hw⟩))
    (Y := TopCat.of (π ⁻¹' ({w} : Set (Fin m → ℂ)) : Set X))
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun y => ⟨⟨y.1, show π y.1 ∈ D by rw [show π y.1 = w from y.2]; exact hND hw⟩,
        Subtype.ext (show π y.1 = w from y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have heq : fibIncl p hw' ≫ α.hom = β.hom ≫ dirIncl π (Set.singleton_subset_iff.2 hw) := rfl
  have h1 := ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map α.hom) n
  have h2 := ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map β.hom) n
  have hcomp : Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (fibIncl p hw' ≫ α.hom)) n) := by
    rw [Functor.map_comp, ConstCoh.Hmap_comp]
    exact hb.comp h1
  rw [heq, Functor.map_comp, ConstCoh.Hmap_comp] at hcomp
  exact (Function.Bijective.of_comp_iff' h2 _).1 hcomp

include hS in
/-- Restriction between nested contractible subsets of a Serre locus is bijective. -/
theorem serreOn_restrict_bijective {N N' : Set (Fin m → ℂ)} (hND : N ⊆ D) (hN' : N' ⊆ N) [ContractibleSpace N]
    [ContractibleSpace N'] {w : Fin m → ℂ} (hw : w ∈ N') (n : ℕ) :
    Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl π hN')) n) := by
  have hb := serreOn_fibre_bijective k π hS N hND (hN' hw) n
  have hb' := serreOn_fibre_bijective k π hS N' (hN'.trans hND) hw n
  have heq : dirIncl π (Set.singleton_subset_iff.2 (hN' hw)) =
      dirIncl π (Set.singleton_subset_iff.2 hw) ≫ dirIncl π hN' := rfl
  rw [heq, Functor.map_comp, ConstCoh.Hmap_comp] at hb
  exact (Function.Bijective.of_comp_iff' hb' _).1 hb

/-- If `eV ∘ f = g ∘ eU` with `eU`, `eV` bijective, then `f` is bijective iff `g` is. -/
lemma bijective_iff_of_square {α β γ δ : Type*} (f : α → β) (g : γ → δ) (eU : α → γ) (eV : β → δ)
    (hU : Function.Bijective eU) (hV : Function.Bijective eV) (hsq : ∀ x, eV (f x) = g (eU x)) :
    Function.Bijective f ↔ Function.Bijective g := by
  have hc : eV ∘ f = g ∘ eU := funext hsq
  constructor
  · intro hf
    have h1 : Function.Bijective (g ∘ eU) := hc ▸ hV.comp hf
    exact (Function.Bijective.of_comp_iff g hU).1 h1
  · intro hg
    have h1 : Function.Bijective (eV ∘ f) := hc ▸ hg.comp hU
    exact (Function.Bijective.of_comp_iff' hV f).1 h1

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- **Sheaf restriction of `k`-cohomology is bijective iff singular restriction is.** -/
theorem extRes_kX_bijective_iff {V U : Opens (TopCat.of (AffPt A))} (h : V ≤ U) (n : ℕ) :
    Function.Bijective (extRes h : Abelian.Ext.{0} (freeOpen U) ((constantSheaf (Opens.grothendieckTopology
      (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj (AddCommGrpCat.of k)) n → _) ↔
      Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (inclOp (homOfLE h))) n) := by
  cases n with
  | zero =>
    exact bijective_iff_of_square _ _ _ _ (affPtConstExtEquivZero k U).bijective
      (affPtConstExtEquivZero k V).bijective fun x => affPtConstExtEquivZero_natural k (homOfLE h) x
  | succ n =>
    exact bijective_iff_of_square _ _ _ _ (affPtConstExtEquivSucc k U n).bijective
      (affPtConstExtEquivSucc k V n).bijective fun x => affPtConstExtEquivSucc_natural k (homOfLE h) n x

/-- **Over a Serre locus, sheaf restriction of `k`-cohomology between nested contractible preimages is
bijective.** -/
theorem extRes_kX_bijective_of_serre (π : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ))
    (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
    {W N : Opens (TopCat.of (Fin m → ℂ))} (hND : (N : Set (Fin m → ℂ)) ⊆ D) (hWN : W ≤ N)
    [ContractibleSpace (N : Set (Fin m → ℂ))] [ContractibleSpace (W : Set (Fin m → ℂ))] {w : Fin m → ℂ}
    (hw : w ∈ W) (n : ℕ) :
    Function.Bijective (extRes ((Opens.map π).monotone hWN) : Abelian.Ext.{0} (freeOpen ((Opens.map π).obj N))
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of k)) n → _) :=
  (extRes_kX_bijective_iff k _ n).2 (serreOn_restrict_bijective k π hS hND hWN hw n)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
