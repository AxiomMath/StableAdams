module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.AffineResolution
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.TotFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tools for the unit ladder of a killing step

* **`bijective_mapπ_of_isWeakEquivalence`**: a weak equivalence of Kan complexes is bijective on
  every positive-degree homotopy group, at every vertex (through geometric realization);
* `Amap_surjective`, `pwMap_app_surjective`: the affine monad and its iterates preserve
  degreewise surjections;
* **`resHom_surjective_of_surjective`**: the resolution of a degreewise surjective pointed map is
  surjective in every linear coordinate, so its totalization is a Kan fibration
  (`fibration_tot_resHom`).
-/

open CategoryTheory Limits Opposite Simplicial Finsupp HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution SSet SSet.modelCategoryQuillen
  StableAdams.ArithmeticFractureSquare.BKRational

section Weak

lemma bijective_homotopyGroup_map_of_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x : X) (n : ℕ)
    (h : Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) g (rfl : g x = g x)))
    (y : Y) (hy : g x = y) :
    Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) g hy) := by
  subst hy
  exact h

/-- **Weak equivalences of Kan complexes are bijective on homotopy groups.** -/
theorem bijective_mapπ_of_isWeakEquivalence {K L : SSet.{u}} [KanComplex K] [KanComplex L]
    (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f) (x : K _⦋0⦌) (n : ℕ) :
    Function.Bijective (KanCx.mapπ f rfl : KanCx.π K (n + 1) x → KanCx.π L (n + 1) (f.app _ x)) := by
  have hw := hf.2 n (realPt K x)
  rw [homotopyGroupMap_eq_map] at hw
  have hmap := bijective_homotopyGroup_map_of_eq _ _ n hw _ (realMap_base f (rfl : f.app _ x = _))
  have hsq : ⇑(realPiMulEquiv L (f.app _ x) n) ∘ (KanCx.mapπ f rfl) =
      HomotopyGroup.map (N := Fin (n + 1)) (SSet.toTop.map f).hom (realMap_base f rfl) ∘
        ⇑(realPiMulEquiv K x n) :=
    funext fun s => (realMap_realPi f rfl n s).symm
  have h2 : Function.Bijective (⇑(realPiMulEquiv L (f.app _ x) n) ∘ (KanCx.mapπ f rfl)) := by
    rw [hsq]
    exact hmap.comp (realPiMulEquiv K x n).bijective
  exact (Function.Bijective.of_comp_iff' (realPiMulEquiv L (f.app _ x) n).bijective _).1 h2

end Weak

section Surj

variable {R : Type u} [CommRing R]

lemma Amap_surjective {X Y : Type u} (f : X → Y) (hf : Function.Surjective f) :
    Function.Surjective (Amap (R := R) f) := fun a =>
  ⟨Amap (Function.surjInv hf) a, by
    rw [← Amap_comp, show f ∘ Function.surjInv hf = id from
      funext (Function.surjInv_eq hf), Amap_id]⟩

lemma pwMap_app_surjective {X Y : SSet.{u}} (φ : X ⟶ Y) (hφ : ∀ p, Function.Surjective (φ.app p))
    (n : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Surjective ((pwMap (simplicialMonad R) n φ).app p) := by
  induction n with
  | zero => exact hφ p
  | succ n ih => exact Amap_surjective (R := R) _ ih

lemma mapDomain_surjective_K {Y Y' : Type u} (g : Y → Y') (hg : Function.Surjective g)
    (w : Y' →₀ R) (hw : w ∈ StableAdams.ArithmeticFractureSquare.ReducedFree.K (R := R) Y') :
    ∃ v : Y →₀ R, v ∈ StableAdams.ArithmeticFractureSquare.ReducedFree.K (R := R) Y ∧ mapDomain g v = w :=
  ⟨mapDomain (Function.surjInv hg) w, mapDomain_mem_K R _ w hw, by
    rw [← mapDomain_comp, show g ∘ Function.surjInv hg = id from
      funext (Function.surjInv_eq hg), mapDomain_id]⟩

/-- **The resolution of a degreewise surjection is surjective in every linear coordinate.** -/
theorem resHom_surjective_of_surjective {X Y : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (φ : X ⟶ Y) (hφ : φ.app _ x₀ = y₀) (hs : ∀ p, Function.Surjective (φ.app p)) (n : ℕ)
    (p : SimplexCategoryᵒᵖ) : Function.Surjective ((resHom (R := R) φ hφ).h.fL n p) := by
  intro w
  obtain ⟨v, hv, hvw⟩ := mapDomain_surjective_K (R := R) _ (pwMap_app_surjective φ hs n p) w.1 w.2
  exact ⟨⟨v, hv⟩, Subtype.ext ((resHom_fL φ hφ n p ⟨v, hv⟩).trans hvw)⟩

/-- **The totalized resolution of a degreewise surjection is a Kan fibration.** -/
theorem fibration_tot_resHom {X Y : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (φ : X ⟶ Y) (hφ : φ.app _ x₀ = y₀) (hs : ∀ p, Function.Surjective (φ.app p)) :
    Fibration (Totalization.Tot.map (resHom (R := R) φ hφ).φ) :=
  PtLin.fibration_tot_of_surjective _ (resHom_surjective_of_surjective φ hφ hs)

end Surj

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
