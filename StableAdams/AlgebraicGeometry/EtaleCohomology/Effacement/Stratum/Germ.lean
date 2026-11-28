/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.SerreFibration.FiberCohomologyLocalSystem
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of a projection to a stratum, and fibre restriction over a Serre locus

Let `σ : P → B` be continuous and `Z ⊆ B` a subset (a stratum).

* `zIncl Z`: the inclusion `i : Z → B`; `sigmaZ σ Z`: the restricted projection `σ_Z : σ⁻¹ Z → Z`.
* `Hmap_comp_eq'`, `Hmap_comp_eq`: singular-cohomology restrictions along equal composites of maps
  agree.
* `serreOn_fibre_bijective'`: `serreOn_fibre_bijective` over an arbitrary base: over a contractible
  subset of a Serre locus, fibre restriction is bijective in every degree.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section fibreStalk

variable (k : Type) [Field k] (n : ℕ) in
/-- Two composable singular-cohomology restrictions along a composite equal to `c`. -/
lemma Hmap_comp_eq' {X Y W : TopCat.{0}} (a : X ⟶ Y) (b : Y ⟶ W) (c : X ⟶ W) (h : a ≫ b = c)
    (s : ConstCoh.H k (TopCat.toSSet.obj W) n) :
    ConstCoh.Hmap k (TopCat.toSSet.map a) n (ConstCoh.Hmap k (TopCat.toSSet.map b) n s) =
      ConstCoh.Hmap k (TopCat.toSSet.map c) n s := by
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, h]

variable (k : Type) [Field k] (n : ℕ) in
/-- Two composites of singular-cohomology restrictions along equal composite maps agree. -/
lemma Hmap_comp_eq {X Y Y' W : TopCat.{0}} (a : X ⟶ Y) (b : Y ⟶ W) (a' : X ⟶ Y') (b' : Y' ⟶ W)
    (h : a ≫ b = a' ≫ b') (s : ConstCoh.H k (TopCat.toSSet.obj W) n) :
    ConstCoh.Hmap k (TopCat.toSSet.map a) n (ConstCoh.Hmap k (TopCat.toSSet.map b) n s) =
      ConstCoh.Hmap k (TopCat.toSSet.map a') n (ConstCoh.Hmap k (TopCat.toSSet.map b') n s) := by
  rw [Hmap_comp_eq' k n a b _ rfl, Hmap_comp_eq' k n a' b' _ rfl, h]

variable {Ps Bs : TopCat.{0}} (σ : Ps ⟶ Bs) (k : Type) [Field k] (n : ℕ)

/-- **Over a contractible subset of a Serre locus, fibre restriction is bijective**, over an arbitrary base. This is
`serreOn_fibre_bijective` with the base `ℂ^m` replaced by any space; the proof is the same. -/
theorem serreOn_fibre_bijective' {D : Set Bs}
    (hS : IsSerreFibration (⟨D.restrictPreimage σ, σ.hom.continuous.restrictPreimage⟩ : C(σ ⁻¹' D, D)))
    (N : Set Bs) (hND : N ⊆ D) [ContractibleSpace N] {w : Bs} (hw : w ∈ N) :
    Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ (Set.singleton_subset_iff.2 hw))) n) := by
  let p : C(σ ⁻¹' D, D) := ⟨D.restrictPreimage σ, σ.hom.continuous.restrictPreimage⟩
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
  let α := TopCat.isoOfHomeo (X := TopCat.of (p ⁻¹' N')) (Y := TopCat.of (σ ⁻¹' N : Set Ps))
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hND y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let β := TopCat.isoOfHomeo (X := TopCat.of (fiber p ⟨w, hND hw⟩))
    (Y := TopCat.of (σ ⁻¹' ({w} : Set Bs) : Set Ps))
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun y => ⟨⟨y.1, show σ y.1 ∈ D by rw [show σ y.1 = w from y.2]; exact hND hw⟩,
        Subtype.ext (show σ y.1 = w from y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have heq : fibIncl p hw' ≫ α.hom = β.hom ≫ dirIncl σ (Set.singleton_subset_iff.2 hw) := rfl
  have h1 := ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map α.hom) n
  have h2 := ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map β.hom) n
  have hcomp : Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (fibIncl p hw' ≫ α.hom)) n) := by
    rw [Functor.map_comp, ConstCoh.Hmap_comp]
    exact hb.comp h1
  rw [heq, Functor.map_comp, ConstCoh.Hmap_comp] at hcomp
  exact (Function.Bijective.of_comp_iff' h2 _).1 hcomp

end fibreStalk

section stratum

variable {Ps Bs : TopCat.{0}} (σ : Ps ⟶ Bs) (Z : Set Bs) (k : Type) [Field k] (n : ℕ)

/-- The inclusion `i : Z → B`. -/
def zIncl : TopCat.of Z ⟶ Bs := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- **The restricted projection** `σ_Z : σ⁻¹ Z → Z`. -/
def sigmaZ : TopCat.of (σ ⁻¹' Z : Set Ps) ⟶ TopCat.of Z :=
  TopCat.ofHom ⟨fun x => ⟨σ x.1, x.2⟩, (σ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

end stratum

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
