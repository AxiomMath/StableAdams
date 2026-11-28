module

import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
import Mathlib.CategoryTheory.Distributive.Monoidal
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.TensorHomotopy
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed cylinder homotopies of pointed simplicial sets

Let `I₊ = Δ[1]₊`, with endpoints `endpt i : S⁰ ⟶ I₊`.

* `endIncl K i = ρ⁻¹ ≫ K ◁ endpt i : K ⟶ K ∧ I₊`: both end inclusions are weak equivalences
  (`endIncl_weak`, from `whisker_endpt_weak`) with the common retraction
  `cylProjP K = K ◁ collapse ≫ ρ` (`endIncl_cylProjP`, from `endpt_collapse`);
* `htpyG`: a cartesian homotopy `K × Δ[1] ⟶ L` constant on the basepoint descends to a pointed
  homotopy `K ∧ I₊ ⟶ L` (`PointedSSet.smashLift`, through
  `(K × Δ[0]) ⨿ (K × Δ[1]) ≅ K × I₊`), with the prescribed ends (`endIncl_htpyG`).
-/

open CategoryTheory MonoidalCategory Limits Simplicial

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.SuspHomology

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

variable (r : ℕ)

/-- The end inclusion `K ≅ K ∧ S⁰ ⟶ K ∧ I₊` at `i`. -/
abbrev endIncl (K : PointedSSet.{0}) (i : Fin 2) : K ⟶ K ⊗ Iplus := (ρ_ K).inv ≫ K ◁ endpt i

/-- The retraction `K ∧ I₊ ⟶ K ∧ S⁰ ≅ K`. -/
abbrev cylProjP (K : PointedSSet.{0}) : K ⊗ Iplus ⟶ K := K ◁ collapse ≫ (ρ_ K).hom

theorem endIncl_cylProjP (K : PointedSSet.{0}) (i : Fin 2) : endIncl K i ≫ cylProjP K = 𝟙 K := by
  simp only [endIncl, cylProjP, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, endpt_collapse, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id]

theorem endIncl_weak (K : PointedSSet.{0}) (i : Fin 2) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (endIncl K i).right := by
  rw [Under.comp_right]
  exact (weak_right_of_iso (ρ_ K).symm).comp (whisker_endpt_weak K i)

/-! ### Pointed homotopies from cartesian homotopies constant on the basepoint -/

open CartesianMonoidalCategory in
/-- `(K × Δ[0]) ⨿ (K × Δ[1]) ≅ K × (Δ[0] ⨿ Δ[1])`. -/
def htpyE (K : SSet.{0}) : (K ⊗ (Δ[0] : SSet.{0})) ⨿ (K ⊗ Δ[1]) ≅ K ⊗ ((Δ[0] : SSet.{0}) ⨿ Δ[1]) :=
  PreservesColimitPair.iso (tensorLeft K) _ _

theorem inl_htpyE (K : SSet.{0}) : coprod.inl ≫ (htpyE K).hom = K ◁ (coprod.inl : (Δ[0] : SSet.{0}) ⟶ _ ⨿ Δ[1]) := by
  simp only [htpyE, PreservesColimitPair.iso_hom, coprodComparison]
  exact coprod.inl_desc _ _

theorem inr_htpyE (K : SSet.{0}) : coprod.inr ≫ (htpyE K).hom = K ◁ (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ _) := by
  simp only [htpyE, PreservesColimitPair.iso_hom, coprodComparison]
  exact coprod.inr_desc _ _

variable {K L : PointedSSet.{0}}

/-- The map to the point `Δ[0]`. -/
abbrev toPt (X : SSet.{0}) : X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X

theorem comp_toPt {X Y : SSet.{0}} (f : X ⟶ Y) : f ≫ toPt Y = toPt X :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

open CartesianMonoidalCategory in
/-- The map `K × I₊ → L` of a cartesian homotopy `H : K × Δ[1] → L`, constant at the base on `K × Δ[0]`. -/
def htpyBar (H : K.right ⊗ Δ[1] ⟶ L.right) : K.right ⊗ ((Δ[0] : SSet.{0}) ⨿ Δ[1]) ⟶ L.right :=
  (htpyE K.right).inv ≫ coprod.desc (toPt _ ≫ L.hom) H

open CartesianMonoidalCategory in
theorem inl_htpyBar (H : K.right ⊗ Δ[1] ⟶ L.right) :
    K.right ◁ (coprod.inl : (Δ[0] : SSet.{0}) ⟶ _ ⨿ Δ[1]) ≫ htpyBar H = toPt _ ≫ L.hom := by
  rw [← inl_htpyE, Category.assoc, htpyBar, Iso.hom_inv_id_assoc, coprod.inl_desc]

theorem inr_htpyBar (H : K.right ⊗ Δ[1] ⟶ L.right) :
    K.right ◁ (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ _) ≫ htpyBar H = H := by
  rw [← inr_htpyE, Category.assoc, htpyBar, Iso.hom_inv_id_assoc, coprod.inr_desc]

open CartesianMonoidalCategory in
theorem base_htpyBar (H : K.right ⊗ Δ[1] ⟶ L.right) (hb : K.hom ▷ Δ[1] ≫ H = toPt _ ≫ L.hom) :
    K.hom ▷ ((Δ[0] : SSet.{0}) ⨿ Δ[1]) ≫ htpyBar H = toPt _ ≫ L.hom := by
  rw [← cancel_epi (htpyE (Δ[0] : SSet.{0})).hom]
  refine coprod.hom_ext ?_ ?_
  · rw [← Category.assoc, inl_htpyE, ← Category.assoc, whisker_exchange, Category.assoc, inl_htpyBar]
    simp only [← Category.assoc, comp_toPt]
  · rw [← Category.assoc, inr_htpyE, ← Category.assoc, whisker_exchange, Category.assoc, inr_htpyBar, hb]
    simp only [← Category.assoc, comp_toPt]

open CartesianMonoidalCategory in
/-- **The pointed homotopy `K ∧ I₊ ⟶ L` of a cartesian homotopy constant on the basepoint.** -/
def htpyG (H : K.right ⊗ Δ[1] ⟶ L.right) (hb : K.hom ▷ Δ[1] ≫ H = toPt _ ≫ L.hom) : K ⊗ Iplus ⟶ L :=
  PointedSSet.smashLift (X := K) (Y := Iplus) (htpyBar H)
    (fun n y => by
      have := congrArg (fun φ => φ.app n (SSet.stdSimplex.const 0 0 n, y)) (base_htpyBar H hb)
      exact this.trans (PointedSSet.hom_app L n _))
    (fun n x => by
      have := congrArg (fun φ => φ.app n (x, SSet.stdSimplex.const 0 0 n)) (inl_htpyBar H)
      exact this.trans (PointedSSet.hom_app L n _))

open CartesianMonoidalCategory in
/-- **The ends of `htpyG`.** -/
theorem endIncl_htpyG (H : K.right ⊗ Δ[1] ⟶ L.right) (hb : K.hom ▷ Δ[1] ≫ H = toPt _ ≫ L.hom)
    (i : Fin 2) (f : K ⟶ L) (hf : lift (𝟙 K.right) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = f.right) :
    endIncl K i ≫ htpyG H hb = f := by
  apply Under.UnderMorphism.ext
  ext n x
  change (htpyG H hb).right.app n ((K ◁ endpt i).right.app n ((ρ_ K).inv.right.app n x)) = f.right.app n x
  rw [PointedSSet.rightUnitor_inv_app_apply, PointedSSet.whiskerLeft_app_smashMk,
    StableAdams.ConnectiveComplexKTheory.SymStab.endpt_app_unit]
  change (htpyBar H).app n (x, (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]).app n
    (SSet.stdSimplex.const 1 i n)) = f.right.app n x
  have h1 := congrArg (fun φ => φ.app n (x, SSet.stdSimplex.const 1 i n)) (inr_htpyBar H)
  have h2 := congrArg (fun φ => φ.app n x) hf
  exact h1.trans h2

end StableAdams.PLocalPicardGroup.SuspHomology
